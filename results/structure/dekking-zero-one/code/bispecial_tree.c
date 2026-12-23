/* The tree T_k of Remark 10.2: T_0 = {empty}, T_{k+1} = {P_c(u)}.  For every k <= N this program computes, over all of T_k,
 * the least and largest length, the largest |w(u)| with w(u) = #2(u) - #1(u), and the largest |w| of a strip of k steps (the
 * part of a word of T_k to the left of the central gap; the parts to the right are strips read backwards).  Exact integers.
 * Reversal maps the subtree over 21 onto the subtree over 12, so only the latter is walked (words are read from both ends).
 * Words are built up to level N-1; the numbers of level N follow from the run formulas.   Usage: bispecial_tree N   */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 40
static int N; static unsigned char *w[MX]; static long len[MX], mid[MX];      /* mid = length of the left part */
static long lmin[MX], lmax[MX], wmax[MX], gmax[MX];
static void rec(int t, long L, long om, long ol, long or_) {
  if (L < lmin[t]) lmin[t] = L;
  if (L > lmax[t]) lmax[t] = L;
  if (labs(om) > wmax[t]) wmax[t] = labs(om);
  if (labs(ol) > gmax[t]) gmax[t] = labs(ol);
  if (labs(or_) > gmax[t]) gmax[t] = labs(or_);
}
static void walk(int t) {
  const unsigned char *u = w[t]; long m = len[t], h = mid[t], i, two = 0;
  long a = 0, b = 0;                                   /* alternating sums of the two parts, as if the runs of colour x = 3-c count + */
  for (i = 0; i < h; i++) { two += u[i] - 1; a += (i & 1) ? -(long)u[i] : u[i]; }
  for (; i < m; i++)      { two += u[i] - 1; b += (i & 1) ? -(long)u[i] : u[i]; }
  long L = m + two + 2;                                /* |P_c(u)| */
  long pad = (m & 1) ? -1 : 1;                         /* right pad: colour c if m is odd (sign -), else 3-c (sign +) */
  /* with colour x counted +1 and colour c counted -1: left pad -1, runs a + b, right pad */
  long ol = -1 + a, or_ = b + pad;
  rec(t + 1, L, ol + or_, ol, or_);                    /* the other child is the complement: same absolute values */
  if (t + 1 == N) return;
  for (int c = 1; c <= 2; c++) {
    unsigned char *v = w[t + 1], *p = v; int x = 3 - c;
    *p++ = c;
    for (i = 0; i < m; i++) { if (i == h) mid[t + 1] = p - v; *p++ = x; if (u[i] == 2) *p++ = x; x = 3 - x; }
    *p++ = x; len[t + 1] = p - v;
    if (len[t + 1] != L) { puts("length formula fails"); exit(1); }
    walk(t + 1);
  }
}
int main(int argc, char **argv) {
  N = argc > 1 ? atoi(argv[1]) : 18;
  if (N < 2 || N > 30) return 2;
  double c = 8; for (int t = 0; t <= N; t++) { w[t] = malloc((size_t)c + 64); c *= 5.0 / 3; lmin[t] = 1L << 60; lmax[t] = -1; }
  rec(0, 0, 0, 0, 0); rec(1, 2, 0, 1, 1);
  w[1][0] = 1; w[1][1] = 2; len[1] = 2; mid[1] = 1; walk(1);
  puts("k  least length  largest length  max|w| on T_k  max|w| on strips of k steps");
  for (int t = 0; t <= N; t++) printf("%d %ld %ld %ld %ld\n", t, lmin[t], lmax[t], wmax[t], gmax[t]);
  for (int t = 0; t < N; t++) if (lmax[t] >= lmin[t + 1]) { printf("order fails at %d\n", t); return 1; }
  printf("largest length in T_k < least length in T_(k+1) for k = 0..%d\n", N - 1);
  return 0;
}
