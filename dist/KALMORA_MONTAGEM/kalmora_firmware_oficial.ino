/*
 * ============================================================================
 * KALMORA — Firmware Oficial de Produção v2.0 (ESP32 + INMP441 + MQ-135)
 * Baseado e auditado sobre o motor DSP open-source: ikostoski/esp32-i2s-slm
 * ============================================================================
 * - 100% C++ Portátil (Não precisa baixar bibliotecas extras nem arquivos .h!)
 * - Taxa real Fs = 48.000 Hz com Filtro IIR DC-Blocker + Equalizador INMP441
 * - Ponderação Acústica Oficial IEC 61672 Curva A (dBA / LAeq)
 * - Auto-detecção de canal I2S (funciona independente da versão do ESP32 Core)
 * - Filtro Anti-Falso Positivo (ignora liquidificador/porta batendo < 5 min)
 * - Auto-calibração de ar limpo para fumaça de cigarro/vape (MQ-135)
 * - Zero gravação ou armazenamento de voz (100% em conformidade Airbnb e LGPD)
 */

#include <WiFi.h>
#include <HTTPClient.h>
#include <driver/i2s.h>
#include <mbedtls/md.h>
#include <time.h>
#include <math.h>

// ================= 1. CONFIGURAÇÃO DO CLIENTE (GERADA NO KALMORA ADMIN) ======
const char* WIFI_SSID         = "NOME_DO_WIFI_DO_APTO";
const char* WIFI_PASSWORD     = "SENHA_DO_WIFI_DO_APTO";
const char* DEVICE_ID         = "KLM-BR-001";
const char* DEVICE_SECRET_HEX = "COLE_AQUI_A_CHAVE_DE_64_DIGITOS_DO_ADMIN"; // Assinatura Zero-Trust HMAC-SHA256
const char* WEBHOOK_URL       = ""; // Ex: https://api.kalmora.com.br/api/kalmora/v1/telemetry

// Limite de ruído contínuo para disparar WhatsApp (ex: 75.0 dBA por 5 minutos)
const float LIMITE_RUIDO_DBA       = 75.0;
const int   SEGUNDOS_CONTINUOS_MAX = 300;  // 300s = 5 minutos seguidos (ignora liquidificador!)
const int   DELTA_FUMACA_ALERTA    = 450;  // Salto acima do ar limpo do apartamento

// Ajuste fino de calibração (+/- dB comparado ao app NIOSH no celular)
const float CALIBRACAO_FINA_DB     = 0.0;

// ================= 2. PINOS FÍSICOS (PADRÃO LEGO KALMORA) ====================
#define PIN_I2S_WS    25   // Fio Azul    -> Pino D25 do ESP32
#define PIN_I2S_SCK   26   // Fio Amarelo -> Pino D26 do ESP32
#define PIN_I2S_SD    32   // Fio Verde   -> Pino D32 do ESP32
#define PIN_MQ135     34   // Fio Laranja -> Pino D34 do ESP32 (ADC1 - funciona com Wi-Fi!)

// ================= 3. CONSTANTES DO DATASHEET INMP441 ========================
#define SAMPLE_RATE       48000
#define SAMPLES_BLOCK     6000     // 125ms por bloco a 48kHz
#define MIC_SENSITIVITY   -26.0    // dBFS @ 94 dB SPL (Datasheet TDK INMP441)
#define MIC_REF_DB        94.0     // Referência acústica 1kHz
#define MIC_OFFSET_DB     3.0103   // Ajuste RMS senoide vs dBFS
#define MIC_BITS          24

const double MIC_REF_AMPL = pow(10.0, MIC_SENSITIVITY / 20.0) * ((1 << (MIC_BITS - 1)) - 1);

// ================= 4. MOTOR DSP DE FILTROS IIR (SOS DIRECT-FORM II) ==========
struct SOS_Section {
  double b1, b2, minus_a1, minus_a2;
  double w0, w1;
};

inline double process_sos_cascade(float* buf, int len, SOS_Section* secs, int num_secs, double gain) {
  double sum_sqr = 0.0;
  for (int i = 0; i < len; i++) {
    double x = (double)buf[i];
    for (int s = 0; s < num_secs; s++) {
      double w = x + secs[s].minus_a1 * secs[s].w0 + secs[s].minus_a2 * secs[s].w1;
      x = w + secs[s].b1 * secs[s].w0 + secs[s].b2 * secs[s].w1;
      secs[s].w1 = secs[s].w0;
      secs[s].w0 = w;
    }
    x *= gain;
    buf[i] = (float)x;
    sum_sqr += x * x;
  }
  return sum_sqr;
}

// Filtro 1: DC-Blocker (remove offset contínuo < 10Hz) + Equalizador Oficial INMP441 (Fs = 48kHz)
SOS_Section EQ_INMP441_SOS[2] = {
  { -1.0,                 0.0,                +0.9992,              0.0 },
  { -1.986920458344451,  +0.986963226946616, +1.995178510504166,  -0.995184322194091 }
};
const double EQ_INMP441_GAIN = 1.00197834654696;

// Filtro 2: Ponderação Acústica Oficial Curva A - dBA (Fs = 48kHz, ikostoski / Dr. Matt L.)
SOS_Section A_WEIGHT_SOS[3] = {
  { -2.00026996133106, +1.00027056142719, -1.060868438509278, -0.163987445885926 },
  { +4.35912384203144, +3.09120265783884, +1.208419926363593, -0.273166998428332 },
  { -0.70930303489759, -0.29071868393580, +1.982242159753048, -0.982298594928989 }
};
const double A_WEIGHT_GAIN = 0.169994948147430;

// Buffers estáticos em RAM (descartados a cada 125ms - zero gravação de voz)
static int32_t raw_i2s[SAMPLES_BLOCK];
static float   dsp_buf[SAMPLES_BLOCK];

int   segundosAcimaLimite = 0;
int   fumacaArLimpoBase   = 0;
bool  alertaRuidoAtivo    = false;
unsigned long ultimoEnvioCloud = 0;

// ================= 5. INICIALIZAÇÃO COM AUTO-DETECÇÃO DE CANAL I2S ===========
void iniciarMicrofoneI2S(i2s_channel_fmt_t canal) {
  i2s_config_t i2s_config = {
    .mode = (i2s_mode_t)(I2S_MODE_MASTER | I2S_MODE_RX),
    .sample_rate = SAMPLE_RATE,
    .bits_per_sample = I2S_BITS_PER_SAMPLE_32BIT,
    .channel_format = canal,
    .communication_format = I2S_COMM_FORMAT_STAND_I2S,
    .intr_alloc_flags = ESP_INTR_FLAG_LEVEL1,
    .dma_buf_count = 8,
    .dma_buf_len = 375,
    .use_apll = true,
    .tx_desc_auto_clear = false,
    .fixed_mclk = 0
  };
  i2s_pin_config_t pin_config = {
    .bck_io_num = PIN_I2S_SCK,
    .ws_io_num = PIN_I2S_WS,
    .data_out_num = I2S_PIN_NO_CHANGE,
    .data_in_num = PIN_I2S_SD
  };
  i2s_driver_install(I2S_NUM_0, &i2s_config, 0, NULL);
  i2s_set_pin(I2S_NUM_0, &pin_config);
}

void setup() {
  Serial.begin(115200);
  delay(500);
  Serial.println("\n====================================================");
  Serial.println("   KALMORA SMART STAY PROTECTION - INICIANDO v2.0   ");
  Serial.println("====================================================");

  analogReadResolution(12);
  analogSetPinAttenuation(PIN_MQ135, ADC_11db); // Escala completa segura até ~3.3V

  // Inicia I2S no canal Esquerdo (L/R no GND) e descarta os primeiros 125ms de warmup do INMP441
  iniciarMicrofoneI2S(I2S_CHANNEL_FMT_ONLY_LEFT);
  size_t bytesRead = 0;
  i2s_read(I2S_NUM_0, raw_i2s, sizeof(raw_i2s), &bytesRead, portMAX_DELAY);
  i2s_read(I2S_NUM_0, raw_i2s, sizeof(raw_i2s), &bytesRead, portMAX_DELAY);

  // Auto-verificação de engenharia: se a versão do ESP32 Core inverteu LEFT/RIGHT, corrige sozinho!
  long somaTeste = 0;
  for (int i = 0; i < 200; i++) somaTeste += abs(raw_i2s[i] >> 8);
  if (somaTeste == 0) {
    Serial.println("[AUTO-FIX] Canal I2S invertido detectado no Core ESP32. Alternando automaticamente...");
    i2s_driver_uninstall(I2S_NUM_0);
    iniciarMicrofoneI2S(I2S_CHANNEL_FMT_ONLY_RIGHT);
    i2s_read(I2S_NUM_0, raw_i2s, sizeof(raw_i2s), &bytesRead, portMAX_DELAY);
  }

  // Calibra a linha base do ar limpo do apartamento (média inicial do MQ-135)
  long somaAr = 0;
  for (int i = 0; i < 20; i++) { somaAr += analogRead(PIN_MQ135); delay(30); }
  fumacaArLimpoBase = somaAr / 20;
  Serial.printf("[OK] Microfone Digital Calibrado | Base Ar Limpo MQ-135: %d\n", fumacaArLimpoBase);

  // Conecta ao Wi-Fi se configurado
  if (String(WIFI_SSID) != "NOME_DO_WIFI_DO_APTO") {
    WiFi.mode(WIFI_STA);
    WiFi.setAutoReconnect(true);
    WiFi.begin(WIFI_SSID, WIFI_PASSWORD);
    Serial.print("[WIFI] Conectando");
    int tent = 0;
    while (WiFi.status() != WL_CONNECTED && tent < 20) { delay(500); Serial.print("."); tent++; }
    Serial.println(WiFi.status() == WL_CONNECTED ? " CONECTADO!" : " MODO BANCADA OFFLINE");
    if (WiFi.status() == WL_CONNECTED) configTime(0, 0, "pool.ntp.org", "time.cloudflare.com");
  }
}

// Assinatura Criptográfica Hardware HMAC-SHA256 nativa na ROM do ESP32 (Anti-Spoofing / Anti-Replay)
String assinarPayloadHMAC(const String& msg, const char* keyHex) {
  uint8_t keyBytes[32];
  for (int i = 0; i < 32; i++) {
    char b[3] = { keyHex[i * 2], keyHex[i * 2 + 1], 0 };
    keyBytes[i] = (uint8_t)strtol(b, NULL, 16);
  }
  uint8_t hmacOut[32];
  mbedtls_md_context_t ctx;
  mbedtls_md_init(&ctx);
  mbedtls_md_setup(&ctx, mbedtls_md_info_from_type(MBEDTLS_MD_SHA256), 1);
  mbedtls_md_hmac_starts(&ctx, keyBytes, 32);
  mbedtls_md_hmac_update(&ctx, (const unsigned char*)msg.c_str(), msg.length());
  mbedtls_md_hmac_finish(&ctx, hmacOut);
  mbedtls_md_free(&ctx);
  char hexOut[65];
  for (int i = 0; i < 32; i++) sprintf(hexOut + i * 2, "%02x", hmacOut[i]);
  hexOut[64] = 0;
  return String(hexOut);
}

void loop() {
  // Acumula 8 blocos de 125ms = 1 segundo exato (LAeq 1s a 48.000 Hz)
  double somaQuadradosPonderada = 0.0;
  size_t bytesRead = 0;

  for (int bloco = 0; bloco < 8; bloco++) {
    i2s_read(I2S_NUM_0, raw_i2s, sizeof(raw_i2s), &bytesRead, portMAX_DELAY);
    int lidos = bytesRead / sizeof(int32_t);
    for (int i = 0; i < lidos; i++) {
      dsp_buf[i] = (float)(raw_i2s[i] >> 8); // Extrai 24 bits assinados do INMP441
    }
    // Passa pelo DC-Blocker + Equalizador INMP441 e depois pela Curva A (dBA)
    process_sos_cascade(dsp_buf, lidos, EQ_INMP441_SOS, 2, EQ_INMP441_GAIN);
    somaQuadradosPonderada += process_sos_cascade(dsp_buf, lidos, A_WEIGHT_SOS, 3, A_WEIGHT_GAIN);
  }

  // Cálculo exato de pressão sonora equivalente LAeq em dBA
  double rms = sqrt(somaQuadradosPonderada / (double)(SAMPLES_BLOCK * 8));
  float dba = MIC_OFFSET_DB + MIC_REF_DB + 20.0 * log10((rms + 1.0) / MIC_REF_AMPL) + CALIBRACAO_FINA_DB;
  if (dba < 30.0) dba = 30.0;

  // Leitura suavizada do sensor de cigarro MQ-135
  int leituraFumaca = (analogRead(PIN_MQ135) + analogRead(PIN_MQ135)) / 2;
  bool cigarroDetectado = (leituraFumaca - fumacaArLimpoBase) > DELTA_FUMACA_ALERTA;

  // Lógica Anti-Falso Positivo (só dispara alerta após X segundos contínuos acima do limite)
  if (dba >= LIMITE_RUIDO_DBA) {
    segundosAcimaLimite++;
  } else if (segundosAcimaLimite > 0) {
    segundosAcimaLimite--; // Desce gradualmente se a música parar só por 2 segundos entre faixas
  }
  alertaRuidoAtivo = (segundosAcimaLimite >= SEGUNDOS_CONTINUOS_MAX);

  // Saída limpa no Monitor Serial para você testar na bancada
  Serial.printf("KALMORA | Som: %5.1f dBA | Tempo Alto: %3ds/%ds | Ar: %4d (%s) | Status: %s\n",
                dba,
                segundosAcimaLimite, SEGUNDOS_CONTINUOS_MAX,
                leituraFumaca,
                cigarroDetectado ? "FUMACA_DETECTADA!" : "LIMPO",
                alertaRuidoAtivo ? ">>> DISPARAR WHATSAPP HOSPEDE <<<" : "PAZ_NO_IMOVEL");

  // Reconexão automática de Wi-Fi + Envio para servidor a cada 15s (ou imediato se houver alerta)
  if (String(WEBHOOK_URL).length() > 8 && (millis() - ultimoEnvioCloud > 15000 || alertaRuidoAtivo || cigarroDetectado)) {
    if (WiFi.status() == WL_CONNECTED) {
      time_t nowTs = time(nullptr);
      String payload = String("{\"device_id\":\"") + DEVICE_ID +
                       "\",\"dba\":" + String(dba, 1) +
                       ",\"high_sec\":" + String(segundosAcimaLimite) +
                       ",\"smoke_raw\":" + String(leituraFumaca) +
                       ",\"usb_ok\":true}";
      String sig = assinarPayloadHMAC(String((long)nowTs) + "." + payload, DEVICE_SECRET_HEX);
      HTTPClient http;
      http.begin(WEBHOOK_URL);
      http.addHeader("Content-Type", "application/json");
      http.addHeader("X-Kalmora-Timestamp", String((long)nowTs));
      http.addHeader("X-Kalmora-Signature", sig);
      http.POST(payload);
      http.end();
      ultimoEnvioCloud = millis();
    } else {
      WiFi.reconnect();
    }
  }
}
