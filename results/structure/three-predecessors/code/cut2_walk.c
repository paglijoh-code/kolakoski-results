/* cut2_walk.c: (letters numbered from 0; the cuts are those of the note) columns of the cuts of K on D = 28 bits, by c(n+1) = T_{K[n]} c(n), with tables of T_1, T_2 on 26 bits and
   two levels of recursion.  No long prefix of K is stored: only the letters up to N/1.3.
   For the columns v = c(2), O, I, a = C(v), 1v, 0a: the largest agreement over cuts 3 <= n < N (n >= 1 for O, n >= 2 for I),
   split by the letter before the cut.  If the largest agreement is < D, no cut below N carries the column.
   gcc -O2 -o cut2_walk cut2_walk.c && ./cut2_walk 100000000      (about 40 s, 0.8 GB) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t U;
#ifndef D
#define D 28
#endif
enum {B = 26};
static U *T[3];
static U adv(int a, U x, int d) {                 /* T_a on d bits, bit 0 = first bit */
  if (d <= B) return T[a][x & ((1u << d) - 1)] & ((1u << d) - 1);
  U b = x & 1, s = x >> 1;
  for (int i = 0; i < a; i++) s = adv(1 + b, s, d - 1);
  return (1 - b) | (s << 1);
}
int main(int c, char **w) {
  long N = atol(w[1]);
  for (int a = 1; a < 3; a++) T[a] = calloc(1u << B, 4);
  /* tables, one depth at a time */
  U *P1 = malloc(4), *P2 = malloc(4); P1[0] = P2[0] = 0;
  for (int m = 1; m <= B; m++) {
    U n = 1u << m, *Q1 = m == B ? T[1] : malloc(4l * n), *Q2 = m == B ? T[2] : malloc(4l * n);
    for (U x = 0; x < n; x++) {
      U b = x & 1, s = x >> 1, y = b ? P2[s] : P1[s];
      Q1[x] = (1 - b) | (y << 1); Q2[x] = (1 - b) | ((b ? P2[y] : P1[y]) << 1);
    }
    free(P1); free(P2); P1 = Q1; P2 = Q2;
  }
  long M = (long)(N / 1.3) + 10; unsigned char *K = malloc(M);
  K[0] = 1; K[1] = K[2] = 2; long len = 3;
  for (long r = 2; len < M; r++) for (int t = 0; t < K[r] && len < M; t++) K[len++] = 1 + (r & 1);
  U mask = (1u << D) - 1, I = mask, v = adv(2, I, D), a = ~v & mask, v1 = (1 | (v << 1)) & mask, a0 = (a << 1) & mask;
  const char *nm[6] = {"v=c(2)", "O", "I", "a=Cv", "1v", "0a"}; U tg[6] = {v, 0, I, a, v1, a0}; long lo[6] = {3, 1, 2, 1, 1, 1};
  printf("v = "); for (int i = 0; i < D; i++) printf("%u", (v >> i) & 1); puts("");
  int best[6][3] = {{0}}; long at[6][3] = {{0}}; long cnt[6][D + 2] = {{0}};
  long Q = 20000000; if (Q > M - 1) Q = M - 1;     /* control: the table walk against direct iteration of P */
  U *P = malloc(4 * (Q + 1)); P[0] = 0; for (long i = 0; i < Q; i++) P[i + 1] = P[i] + K[i];
  long tested = 0, bad = 0;
  U x = 0; long run = 0; int left = K[0], prev = 0;
  for (long n = 0; n < N; n++) {
    for (int q = 0; q < 6; q++) if (n >= lo[q]) {
      U z = (x ^ tg[q]) & mask; int k = z ? __builtin_ctz(z) : D; cnt[q][k]++;
      if (k > best[q][prev]) { best[q][prev] = k; at[q][prev] = n; }
    }
    if (n < 200000) { long m = n; for (int j = 0; j < D; j++) { tested++; bad += (m & 1) != ((x >> j) & 1); if (m > Q) break; m = P[m]; } }
    int let = 1 + (run & 1); if (n < M && K[n] != let) { puts("BAD"); return 1; }
    x = adv(let, x, D); prev = let; if (--left == 0) left = K[++run];
  }
  printf("control against P: %ld bits compared, %ld differ\n", tested, bad);
  printf("cuts n < %ld, %d bits\n", N, D);
  for (int q = 0; q < 6; q++) printf("%-7s largest agreement: after a 1: %d (n=%ld), after a 2: %d (n=%ld)\n", nm[q], best[q][1], at[q][1], best[q][2], at[q][2]);
  printf("exact agreement k with v, counts for k = 16..D:"); for (int k = 16; k <= D; k++) printf(" %ld", cnt[0][k]); puts("");
}
