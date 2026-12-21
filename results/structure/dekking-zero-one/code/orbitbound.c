/* Exact finite check: no finite sigma,P-orbit with at most S rays.
   For every Lyndon word u over {1,2} of length p<=S other than "1", and the
   rotations r = sigma^j u^inf with r_0 = 2 (tried in order until one works),
   compute the prefix of P(r) = g_{r_1}(sigma^2 r):
       o_k = y_k xor (|W_k| mod 2),  W_0=[r_1], W_{k+1}=E_{y_k}(W_k),  y=sigma^2 r,
   and refute every (q',p') with q'+p'<=S: for each p'<=S we need some
   i >= S-p' with o_i != o_{i+p'}.  Words that are never refuted are printed.
   Usage: orbitbound S [LMAX]                                              */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int S, LMAX;
static long CAP = 200000000L;

/* returns 1 if refuted */
static int test_rotation(const char *u, int p, int j, char *A, char *B, int *Lused) {
    char o[512]; int refuted[256]; int nref = 0;
    memset(refuted, 0, sizeof(refuted));
    #define RR(t) (u[((j)+(t))%p])
    int c = RR(1);
    /* y_k = RR(k+2) */
    long n = 1; A[0] = (char)c;
    for (int k = 0; k < LMAX; k++) {
        int yk = RR(k + 2);
        o[k] = (char)((n & 1) ? 3 - yk : yk);
        /* update refutations with new index k as i+p' */
        for (int pp = 1; pp <= S; pp++) {
            if (refuted[pp]) continue;
            int i = k - pp;
            if (i >= S - pp && i >= 0 && o[i] != o[k]) { refuted[pp] = 1; nref++; }
        }
        if (nref == S) { *Lused = k + 1; return 1; }
        /* expand W_k -> W_{k+1} with first run colour yk; we only need its
           length next round, but must also have the word for later rounds */
        long m = 0; for (long t = 0; t < n; t++) m += A[t];
        if (m > CAP) { *Lused = k + 1; return 0; }
        char col = (char)yk; long pos = 0;
        for (long t = 0; t < n; t++) { B[pos++] = col; if (A[t] == 2) B[pos++] = col; col = (char)(3 - col); }
        char *tmp = A; A = B; B = tmp; n = m;
        /* note: after swap the caller's buffers are reused symmetrically */
    }
    *Lused = LMAX; return 0;
}

int main(int argc, char **argv) {
    S = atoi(argv[1]); LMAX = argc > 2 ? atoi(argv[2]) : S + 25;
    char *A = malloc(CAP + 16), *B = malloc(CAP + 16);
    long count = 0, unresolved = 0; int maxL = 0; long rotsum = 0;
    /* Duval: generate Lyndon words of length <= S over {1,2} */
    int w[260]; int len = 1; w[0] = 1;
    while (len > 0) {
        int p = len;
        char u[260]; for (int t = 0; t < p; t++) u[t] = (char)w[t];
        int has2 = 0; for (int t = 0; t < p; t++) if (u[t] == 2) has2 = 1;
        if (has2) {
            count++;
            int ok = 0;
            for (int j = 0; j < p && !ok; j++) {
                if (u[j] != 2) continue;
                int L; rotsum++;
                if (test_rotation(u, p, j, A, B, &L)) { ok = 1; if (L > maxL) maxL = L; }
            }
            if (!ok) { unresolved++; printf("UNRESOLVED "); for (int t = 0; t < p; t++) putchar('0'+u[t]); putchar('\n'); }
        }
        /* next Lyndon word */
        for (int t = len; t < S; t++) w[t] = w[t % len];
        len = S;
        while (len > 0 && w[len - 1] == 2) len--;
        if (len > 0) w[len - 1]++;
    }
    printf("S=%d LMAX=%d: %ld Lyndon words containing 2 checked, %ld rotations tried, unresolved %ld, max prefix length used %d\n",
           S, LMAX, count, rotsum, unresolved, maxL);
    return 0;
}
