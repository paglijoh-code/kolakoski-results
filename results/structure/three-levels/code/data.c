/* For the sequence over {a,b} that starts with a and equals its own run-length sequence:
   d(p) = length of the shortest balanced block at the cut p, e_k(p) = distance from p to the end of the k-fold image
   of the shortest balanced block at the k-th ancestor. Prints max over p <= 0.9 N of the finite values min(d,e_k), with its first place.
   Only blocks (and images) that end inside the first N letters are used. If at least one of the two does, min(d,e_k) is exact.
   Cuts for which neither ends inside are counted separately.
   Usage: data a b N kmax */
#include <stdio.h>
#include <stdlib.h>
int main(int c, char **v) {
    long a = atol(v[1]), b = atol(v[2]), N = atol(v[3]), n = 0, i, p; int kmax = atoi(v[4]), k;
    const long INF = 1L << 60;
    unsigned char *x = malloc(N + 1);
    int *P = malloc((N + 1) * sizeof(int)), *par = malloc((N + 1) * sizeof(int)), *S = malloc((N + 1) * sizeof(int));
    int *nx = malloc((N + 1) * sizeof(int)), *last = malloc((2 * N + 1) * sizeof(int)), *anc = malloc((N + 1) * sizeof(int));
    /* x[1..N]; run i has letter a for i odd, b for i even */
    for (i = 1; n < N; i++) {
        long t = (i % 2) ? a : b, len;
        len = i == 1 ? a : i == 2 ? b : x[i];
        while (len-- && n < N) x[++n] = t;
    }
    P[0] = 0; S[0] = 0;
    for (i = 1; i <= N; i++) { long q = P[i-1] + x[i]; P[i] = q > N || P[i-1] > N ? N + 1 : q; S[i] = S[i-1] + (x[i] == b ? 1 : -1); }
    /* P[m] = end of run m (N+1 if beyond N); par = parent; nx[p] = end of the shortest balanced block at p, or -1 */
    long m = 0; for (p = 0; p <= N; p++) { while (m < N && P[m+1] <= p) m++; par[p] = m; }
    for (i = 0; i <= 2 * N; i++) last[i] = -1;
    for (p = N; p >= 0; p--) { nx[p] = last[S[p] + N]; last[S[p] + N] = p; }
    for (p = 0; p <= N; p++) anc[p] = p;
    long lim = N / 10 * 9;
    for (k = 1; k <= kmax; k++) {
        long best = 0, at = 0, both = 0;
        for (p = 0; p <= lim; p++) {
            anc[p] = par[anc[p]];
            long d = nx[p] < 0 ? INF : nx[p] - p, e = INF, q = nx[anc[p]]; int j;
            if (q >= 0) { for (j = 0; j < k && q <= N; j++) q = P[q]; if (q <= N) e = q - p; }
            long w = d < e ? d : e;
            if (w == INF) both++; else if (w > best) { best = w; at = p; }
        }
        printf("{%ld,%ld} N=%ld k=%d: largest finite min(d,e) = %ld at p = %ld; places with neither block inside: %ld\n", a, b, N, k, best, at, both);
    }
    return 0;
}
