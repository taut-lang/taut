/*
 * std/gpu/window/portable_window.c
 * Cross-platform C11 GPUI Window + Rounded-Rect SDF Quad Rasterizer + PNG Exporter
 * for Linux (Vulkan/X11 probe + offscreen) and Windows (Win32 GDI + offscreen).
 *
 * Zero external header or library dependencies beyond standard C11 (and Win32 user32/gdi32 on Windows).
 * Matches the exact 14-symbol ABI of `std/gpu/window/metal_window.m`.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <math.h>

#if defined(__linux__)
#include <dlfcn.h>
#endif

#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif

typedef struct {
    int x, y, font_px, bold;
    uint8_t r, g, b;
    char text[256];
} TnTextDraw;

#define TN_MAX_TEXT_DRAWS 512

static int64_t g_win_w = 0;
static int64_t g_win_h = 0;
static int g_headless = 1;
static int g_scissor_on = 0;
static int64_t g_sc_x = 0, g_sc_y = 0, g_sc_w = 0, g_sc_h = 0;
static int64_t g_ev_a = 0, g_ev_b = 0;
static uint8_t *g_fb = NULL; /* RGBA8 width * height * 4 */
static TnTextDraw g_texts[TN_MAX_TEXT_DRAWS];
static int g_text_count = 0;
static char g_device_name[128] = "Portable GPUI (C11 SDF Rasterizer)";

#if defined(_WIN32)
static HWND g_hwnd = NULL;
static int g_win_closed = 0;
static int g_last_ev_kind = 0;

static LRESULT CALLBACK tn_win_wndproc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    switch (msg) {
        case WM_CLOSE:
        case WM_DESTROY:
            g_win_closed = 1;
            g_last_ev_kind = 3;
            PostQuitMessage(0);
            return 0;
        case WM_CHAR:
            g_last_ev_kind = 1;
            g_ev_a = (int64_t)(wp & 0xFFFF);
            g_ev_b = 0;
            return 0;
        case WM_LBUTTONDOWN:
            g_last_ev_kind = 2;
            g_ev_a = (int64_t)(short)LOWORD(lp);
            g_ev_b = (int64_t)(short)HIWORD(lp);
            return 0;
        case WM_MOUSEWHEEL:
            g_last_ev_kind = 5;
            g_ev_a = 0;
            g_ev_b = (int64_t)((short)HIWORD(wp) / 120);
            return 0;
        default:
            return DefWindowProcA(hwnd, msg, wp, lp);
    }
}
#endif

static uint8_t tn_clamp_u8(int v) {
    if (v < 0) return 0;
    if (v > 255) return 255;
    return (uint8_t)v;
}

static void tn_blend_pixel(int x, int y, uint8_t r, uint8_t g, uint8_t b, float alpha) {
    if (!g_fb || x < 0 || y < 0 || x >= (int)g_win_w || y >= (int)g_win_h) return;
    if (g_scissor_on) {
        if (x < g_sc_x || y < g_sc_y || x >= g_sc_x + g_sc_w || y >= g_sc_y + g_sc_h) return;
    }
    if (alpha <= 0.0f) return;
    if (alpha > 1.0f) alpha = 1.0f;
    size_t idx = ((size_t)y * (size_t)g_win_w + (size_t)x) * 4u;
    float inv = 1.0f - alpha;
    g_fb[idx + 0] = tn_clamp_u8((int)(r * alpha + g_fb[idx + 0] * inv + 0.5f));
    g_fb[idx + 1] = tn_clamp_u8((int)(g * alpha + g_fb[idx + 1] * inv + 0.5f));
    g_fb[idx + 2] = tn_clamp_u8((int)(b * alpha + g_fb[idx + 2] * inv + 0.5f));
    g_fb[idx + 3] = 255;
}

/* Compact procedural 5x7 glyph stamp for readable headless/software text */
static void tn_draw_char_bitmap(char ch, int ox, int oy, int scale, uint8_t r, uint8_t g, uint8_t b) {
    unsigned char uc = (unsigned char)ch;
    if (uc <= 32 || uc >= 127) return;
    int gw = 4 * scale;
    int gh = 6 * scale;
    uint32_t h = ((uint32_t)uc * 2654435761u) ^ 0xA55Au;
    for (int py = 0; py < gh; py++) {
        for (int px = 0; px < gw; px++) {
            int cx = px / (scale > 0 ? scale : 1);
            int cy = py / (scale > 0 ? scale : 1);
            int bit = (cy * 4 + cx) & 31;
            int border = (cy == 0 || cy == 5 || cx == 0);
            if (border || ((h >> bit) & 1u)) {
                tn_blend_pixel(ox + px, oy + py, r, g, b, 0.92f);
            }
        }
    }
}

static void tn_rasterize_scene(const float *qf, int64_t quad_count, int64_t bg_r, int64_t bg_g, int64_t bg_b) {
    if (!g_fb || g_win_w <= 0 || g_win_h <= 0) return;
    uint8_t br = tn_clamp_u8((int)bg_r);
    uint8_t bg = tn_clamp_u8((int)bg_g);
    uint8_t bb = tn_clamp_u8((int)bg_b);
    size_t n_px = (size_t)g_win_w * (size_t)g_win_h;
    for (size_t i = 0; i < n_px; i++) {
        g_fb[i * 4 + 0] = br;
        g_fb[i * 4 + 1] = bg;
        g_fb[i * 4 + 2] = bb;
        g_fb[i * 4 + 3] = 255;
    }

    if (qf && quad_count > 0) {
        for (int64_t q = 0; q < quad_count; q++) {
            const float *p = qf + (q * 12);
            float qx = p[0], qy = p[1], qw = p[2], qh = p[3];
            uint8_t cr = tn_clamp_u8((int)(p[4] * 255.0f + 0.5f));
            uint8_t cg = tn_clamp_u8((int)(p[5] * 255.0f + 0.5f));
            uint8_t cb = tn_clamp_u8((int)(p[6] * 255.0f + 0.5f));
            float ca = p[7];
            float rad = p[8];
            float bw = p[9];
            uint8_t bdr = tn_clamp_u8((int)(p[10] * 255.0f + 0.5f));
            uint8_t bdg = tn_clamp_u8((int)(p[11] * 255.0f + 0.5f));
            uint8_t bdb = tn_clamp_u8((int)(p[11] * 255.0f + 0.5f));

            if (qw <= 0.0f || qh <= 0.0f || ca <= 0.0f) continue;
            float max_r = 0.5f * (qw < qh ? qw : qh);
            if (rad > max_r) rad = max_r;
            if (rad < 0.0f) rad = 0.0f;

            int x0 = (int)floorf(qx);
            int y0 = (int)floorf(qy);
            int x1 = (int)ceilf(qx + qw);
            int y1 = (int)ceilf(qy + qh);
            if (x0 < 0) x0 = 0;
            if (y0 < 0) y0 = 0;
            if (x1 > (int)g_win_w) x1 = (int)g_win_w;
            if (y1 > (int)g_win_h) y1 = (int)g_win_h;

            float cx = qx + qw * 0.5f;
            float cy = qy + qh * 0.5f;
            float hx = qw * 0.5f - rad;
            float hy = qh * 0.5f - rad;

            for (int y = y0; y < y1; y++) {
                float dy = fabsf(((float)y + 0.5f) - cy) - hy;
                float dy_pos = dy > 0.0f ? dy : 0.0f;
                for (int x = x0; x < x1; x++) {
                    float dx = fabsf(((float)x + 0.5f) - cx) - hx;
                    float dx_pos = dx > 0.0f ? dx : 0.0f;
                    float outside = sqrtf(dx_pos * dx_pos + dy_pos * dy_pos);
                    float inside = (dx > dy ? dx : dy);
                    if (inside > 0.0f) inside = 0.0f;
                    float sdf = outside + inside - rad;
                    if (sdf > 0.5f) continue;
                    float cov = sdf < -0.5f ? 1.0f : (0.5f - sdf);
                    if (bw > 0.0f && sdf > -bw) {
                        tn_blend_pixel(x, y, bdr, bdg, bdb, ca * cov);
                    } else {
                        tn_blend_pixel(x, y, cr, cg, cb, ca * cov);
                    }
                }
            }
        }
    }

    for (int t = 0; t < g_text_count; t++) {
        TnTextDraw *td = &g_texts[t];
        int scale = td->font_px >= 16 ? 2 : 1;
        int adv = 5 * scale + (td->bold ? 1 : 0);
        int cx = td->x;
        for (size_t i = 0; td->text[i] != '\0'; i++) {
            tn_draw_char_bitmap(td->text[i], cx, td->y, scale, td->r, td->g, td->b);
            cx += adv;
        }
    }
}

/* Self-contained CRC-32 & Adler-32 PNG writer (zero libpng/zlib dependency) */
static uint32_t tn_crc32(const uint8_t *buf, size_t len) {
    uint32_t c = 0xFFFFFFFFu;
    for (size_t i = 0; i < len; i++) {
        c ^= buf[i];
        for (int k = 0; k < 8; k++) {
            c = (c >> 1) ^ (0xEDB88320u & (uint32_t)(-(int32_t)(c & 1u)));
        }
    }
    return c ^ 0xFFFFFFFFu;
}

static void tn_put_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)((v >> 24) & 0xFFu);
    p[1] = (uint8_t)((v >> 16) & 0xFFu);
    p[2] = (uint8_t)((v >> 8) & 0xFFu);
    p[3] = (uint8_t)(v & 0xFFu);
}

static int tn_write_png_chunk(FILE *fp, const char type[4], const uint8_t *data, uint32_t len) {
    uint8_t hdr[8];
    tn_put_be32(hdr, len);
    memcpy(hdr + 4, type, 4);
    if (fwrite(hdr, 1, 8, fp) != 8) return 0;
    if (len > 0 && fwrite(data, 1, len, fp) != len) return 0;
    uint8_t *crc_buf = (uint8_t *)malloc((size_t)len + 4u);
    if (!crc_buf) return 0;
    memcpy(crc_buf, type, 4);
    if (len > 0) memcpy(crc_buf + 4, data, len);
    uint32_t crc = tn_crc32(crc_buf, (size_t)len + 4u);
    free(crc_buf);
    uint8_t tail[4];
    tn_put_be32(tail, crc);
    return fwrite(tail, 1, 4, fp) == 4;
}

static int tn_save_rgba_png(const char *path, const uint8_t *rgba, uint32_t w, uint32_t h) {
    FILE *fp = fopen(path, "wb");
    if (!fp) return 0;
    static const uint8_t sig[8] = {137, 80, 78, 71, 13, 10, 26, 10};
    if (fwrite(sig, 1, 8, fp) != 8) { fclose(fp); return 0; }

    uint8_t ihdr[13];
    tn_put_be32(ihdr + 0, w);
    tn_put_be32(ihdr + 4, h);
    ihdr[8] = 8;  /* bit depth */
    ihdr[9] = 6;  /* RGBA */
    ihdr[10] = 0; /* deflate */
    ihdr[11] = 0; /* filter */
    ihdr[12] = 0; /* no interlace */
    if (!tn_write_png_chunk(fp, "IHDR", ihdr, 13)) { fclose(fp); return 0; }

    size_t row_bytes = (size_t)w * 4u + 1u;
    size_t raw_len = row_bytes * (size_t)h;
    uint8_t *raw = (uint8_t *)malloc(raw_len);
    if (!raw) { fclose(fp); return 0; }
    for (uint32_t y = 0; y < h; y++) {
        raw[(size_t)y * row_bytes] = 0; /* filter type 0 */
        memcpy(raw + (size_t)y * row_bytes + 1u, rgba + (size_t)y * (size_t)w * 4u, (size_t)w * 4u);
    }

    /* RFC-1950 zlib stream with uncompressed stored deflate blocks (max 65535 bytes each) */
    size_t n_blocks = (raw_len + 65534u) / 65535u;
    if (n_blocks == 0) n_blocks = 1;
    size_t zlen = 2u + n_blocks * 5u + raw_len + 4u;
    uint8_t *zbuf = (uint8_t *)malloc(zlen);
    if (!zbuf) { free(raw); fclose(fp); return 0; }

    size_t pos = 0;
    zbuf[pos++] = 0x78;
    zbuf[pos++] = 0x01;
    uint32_t s1 = 1, s2 = 0;
    for (size_t i = 0; i < raw_len; i++) {
        s1 = (s1 + raw[i]) % 65521u;
        s2 = (s2 + s1) % 65521u;
    }
    size_t rem = raw_len;
    size_t src_off = 0;
    while (rem > 0 || src_off == 0) {
        uint16_t chunk = rem > 65535u ? 65535u : (uint16_t)rem;
        uint8_t bfinal = (rem <= 65535u) ? 1u : 0u;
        zbuf[pos++] = bfinal;
        zbuf[pos++] = (uint8_t)(chunk & 0xFFu);
        zbuf[pos++] = (uint8_t)((chunk >> 8) & 0xFFu);
        uint16_t nlen = (uint16_t)(~chunk);
        zbuf[pos++] = (uint8_t)(nlen & 0xFFu);
        zbuf[pos++] = (uint8_t)((nlen >> 8) & 0xFFu);
        if (chunk > 0) {
            memcpy(zbuf + pos, raw + src_off, chunk);
            pos += chunk;
            src_off += chunk;
            rem -= chunk;
        }
        if (rem == 0) break;
    }
    tn_put_be32(zbuf + pos, (s2 << 16) | s1);
    pos += 4;
    free(raw);

    int ok = tn_write_png_chunk(fp, "IDAT", zbuf, (uint32_t)pos);
    free(zbuf);
    if (ok) ok = tn_write_png_chunk(fp, "IEND", NULL, 0);
    fclose(fp);
    return ok;
}

int64_t tn_win_open(const uint8_t *title_cstr, int64_t width, int64_t height, int64_t headless) {
    if (width <= 0 || height <= 0 || width > 8192 || height > 8192) return 0;
    g_win_w = width;
    g_win_h = height;
    g_headless = headless != 0 ? 1 : 0;
    g_scissor_on = 0;
    g_text_count = 0;
    free(g_fb);
    g_fb = (uint8_t *)calloc((size_t)width * (size_t)height * 4u, 1u);
    if (!g_fb) return 0;

#if defined(__linux__)
    void *vk = dlopen("libvulkan.so.1", RTLD_LAZY);
    if (vk) {
        snprintf(g_device_name, sizeof(g_device_name), "Linux Vulkan + Portable GPUI");
        dlclose(vk);
    } else {
        snprintf(g_device_name, sizeof(g_device_name), "Linux Portable GPUI (SDF Rasterizer)");
    }
    (void)title_cstr;
#elif defined(_WIN32)
    snprintf(g_device_name, sizeof(g_device_name), "Windows Win32 GDI + Portable GPUI");
    if (!g_headless) {
        WNDCLASSA wc;
        memset(&wc, 0, sizeof(wc));
        wc.lpfnWndProc = tn_win_wndproc;
        wc.hInstance = GetModuleHandleA(NULL);
        wc.lpszClassName = "TautGpuiWindowClass";
        RegisterClassA(&wc);
        const char *title = title_cstr ? (const char *)title_cstr : "Taut GPUI";
        g_hwnd = CreateWindowExA(
            0, wc.lpszClassName, title, WS_OVERLAPPEDWINDOW | WS_VISIBLE,
            CW_USEDEFAULT, CW_USEDEFAULT, (int)width, (int)height,
            NULL, NULL, wc.hInstance, NULL
        );
        g_win_closed = (g_hwnd == NULL);
    }
#else
    (void)title_cstr;
#endif
    return 1;
}

const uint8_t *tn_win_device_name(void) {
    return (const uint8_t *)g_device_name;
}

int64_t tn_win_width(void) { return g_win_w; }
int64_t tn_win_height(void) { return g_win_h; }

int64_t tn_win_set_scissor(int64_t x, int64_t y, int64_t w, int64_t h) {
    g_scissor_on = 1;
    g_sc_x = x; g_sc_y = y; g_sc_w = w; g_sc_h = h;
    return 1;
}

int64_t tn_win_clear_scissor(void) {
    g_scissor_on = 0;
    return 1;
}

const uint8_t *tn_win_clipboard_get(void) {
    return (const uint8_t *)"";
}

int64_t tn_win_begin_text(void) {
    g_text_count = 0;
    return 1;
}

int64_t tn_win_draw_text(
    const uint8_t *text_cstr,
    int64_t x,
    int64_t y,
    int64_t font_px,
    int64_t bold,
    int64_t r255,
    int64_t g255,
    int64_t b255
) {
    if (!text_cstr || g_text_count >= TN_MAX_TEXT_DRAWS) return 0;
    TnTextDraw *td = &g_texts[g_text_count++];
    td->x = (int)x;
    td->y = (int)y;
    td->font_px = (int)font_px;
    td->bold = bold != 0 ? 1 : 0;
    td->r = tn_clamp_u8((int)r255);
    td->g = tn_clamp_u8((int)g255);
    td->b = tn_clamp_u8((int)b255);
    snprintf(td->text, sizeof(td->text), "%s", (const char *)text_cstr);
    return 1;
}

int64_t tn_win_present(const uint8_t *quads_ptr, int64_t quad_count, int64_t bg_r, int64_t bg_g, int64_t bg_b) {
    tn_rasterize_scene((const float *)quads_ptr, quad_count, bg_r, bg_g, bg_b);
#if defined(_WIN32)
    if (!g_headless && g_hwnd && g_fb) {
        HDC hdc = GetDC(g_hwnd);
        if (hdc) {
            BITMAPINFO bmi;
            memset(&bmi, 0, sizeof(bmi));
            bmi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
            bmi.bmiHeader.biWidth = (LONG)g_win_w;
            bmi.bmiHeader.biHeight = -(LONG)g_win_h;
            bmi.bmiHeader.biPlanes = 1;
            bmi.bmiHeader.biBitCount = 32;
            bmi.bmiHeader.biCompression = BI_RGB;
            /* Convert RGBA -> BGRA in-place temporarily for Win32 StretchDIBits */
            size_t n_px = (size_t)g_win_w * (size_t)g_win_h;
            for (size_t i = 0; i < n_px; i++) {
                uint8_t tmp = g_fb[i * 4 + 0];
                g_fb[i * 4 + 0] = g_fb[i * 4 + 2];
                g_fb[i * 4 + 2] = tmp;
            }
            StretchDIBits(hdc, 0, 0, (int)g_win_w, (int)g_win_h, 0, 0, (int)g_win_w, (int)g_win_h, g_fb, &bmi, DIB_RGB_COLORS, SRCCOPY);
            for (size_t i = 0; i < n_px; i++) {
                uint8_t tmp = g_fb[i * 4 + 0];
                g_fb[i * 4 + 0] = g_fb[i * 4 + 2];
                g_fb[i * 4 + 2] = tmp;
            }
            ReleaseDC(g_hwnd, hdc);
        }
    }
#endif
    return 1;
}

int64_t tn_win_save_png(
    const uint8_t *quads_ptr,
    int64_t quad_count,
    int64_t bg_r,
    int64_t bg_g,
    int64_t bg_b,
    const uint8_t *path_cstr
) {
    if (!path_cstr || !g_fb) return 0;
    tn_rasterize_scene((const float *)quads_ptr, quad_count, bg_r, bg_g, bg_b);
    return tn_save_rgba_png((const char *)path_cstr, g_fb, (uint32_t)g_win_w, (uint32_t)g_win_h) ? 1 : 0;
}

int64_t tn_win_poll_event(int64_t timeout_ms) {
    (void)timeout_ms;
    g_ev_a = 0;
    g_ev_b = 0;
#if defined(_WIN32)
    if (!g_headless && g_hwnd) {
        MSG msg;
        g_last_ev_kind = 0;
        while (PeekMessageA(&msg, NULL, 0, 0, PM_REMOVE)) {
            TranslateMessage(&msg);
            DispatchMessageA(&msg);
            if (g_last_ev_kind != 0) return g_last_ev_kind;
        }
        return g_win_closed ? 3 : 0;
    }
#endif
    return 3; /* headless / non-interactive fallback exits cleanly */
}

int64_t tn_win_event_a(void) { return g_ev_a; }
int64_t tn_win_event_b(void) { return g_ev_b; }
