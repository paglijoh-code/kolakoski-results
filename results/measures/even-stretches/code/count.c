/* F(n,d) and Z(n,d) of NOTE.md for the letters 1 and 2. All counts are exact 64-bit integers, collected by the length
   of the tile; the last step divides and adds them in long double. Usage: count nmin nmax   (d = n)
   Letters are stored as 0, 1. A column has n binary digits, highest digit = first row below. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define MAXLEN 4096
static int n; static uint32_t *G[2]; static uint32_t *N; static uint64_t S[MAXLEN], O[MAXLEN];

static void tables(void) {                      /* G[a][x]: column after one letter a, if x is the column before it */
  for (int a = 0; a < 2; a++) { free(G[a]); G[a] = calloc(1, sizeof(uint32_t)); }
  for (int k = 1; k <= n; k++) {
    uint32_t h = 1u << (k - 1), *H[2];
    for (int a = 0; a < 2; a++) {
      H[a] = malloc(2 * h * sizeof(uint32_t));
      for (int top = 0; top < 2; top++) for (uint32_t x = 0; x < h; x++) {
        uint32_t r = x; for (int i = 0; i <= a; i++) r = G[top][r];
        H[a][top * h + x] = (1 - top) * h + r; }
    }
    for (int a = 0; a < 2; a++) { free(G[a]); G[a] = H[a]; }
  }
}

static void tile(const uint8_t *t, int len) {
  static uint32_t q[MAXLEN];
  if (len >= MAXLEN) { puts("too long"); exit(1); }
  for (uint32_t y = 0; y < (1u << n); y += 2) { /* the last digit of y only exchanges the two twins */
    uint32_t x = y;
    for (int i = 0; i < len; i++) { q[i] = 2 * x + t[i]; N[q[i]]++; x = G[t[i]][x]; }
    int64_t s = 0, o = 0;                       /* sums over cells of the number of equal types, minus twins */
    for (int i = 0; i < len; i++) { int64_t a = N[q[i]], b = N[q[i] ^ 2]; s += a; o += a - b; }
    for (int i = 0; i < len; i++) N[q[i]] = 0;
    S[len] += s; O[len] += o;                   /* o >= 0: it is a sum of squares */
  }
}

static void down(const uint8_t *t, int len, int k) {
  if (!k) { tile(t, len); return; }
  uint8_t *u = malloc(2 * len);
  for (int a = 0; a < 2; a++) {
    int p = 0; for (int i = 0; i < len; i++) for (int j = 0; j <= t[i]; j++) u[p++] = a ^ (i & 1);
    down(u, p, k - 1); }
  free(u);
}

int main(int argc, char **argv) {
  if (argc != 3) return 1;
  for (n = atoi(argv[1]); n <= atoi(argv[2]); n++) {
    tables(); N = calloc(4u << n, sizeof(uint32_t));
    for (int i = 0; i < MAXLEN; i++) S[i] = O[i] = 0;
    for (uint8_t a = 0; a < 2; a++) down(&a, 1, n);
    long double f = 0, z = 0, w = 1, diag = 1; int longest = 0;
    for (int i = 1; i < MAXLEN; i++) if (S[i]) { f += (long double)S[i] / i; z += (long double)O[i] / i; longest = i; }
    for (int i = 0; i < n; i++) { w /= 3; diag *= 4.0L / 3; }
    printf("n %2d  Z %10.6Lf  (4/3)^n %10.6Lf  2^(n+1)F %10.6Lf  pairs i<>j in it %9.6Lf  longest tile %d\n",
           n, z * w, diag, 2 * f * w, fabsl(2 * f * w - 2 * diag) < 1e-12L ? 0.0L : 2 * f * w - 2 * diag, longest);
    free(N);
  }
  return 0;
}
