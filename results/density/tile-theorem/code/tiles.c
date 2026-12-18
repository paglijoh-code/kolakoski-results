/* tiles.c -- exact max and min of depth-n tile lengths over ALL types (a, gamma), a in {1,2}, gamma in {0,1}^n.
 *
 * A type's tile: u_0 = a, u_{j+1} = E_{gamma_j}(u_j), L = |u_n|; E_q expands a word into runs of lengths w[i]
 * with alternating letters starting at 1+q.
 *
 * Exact composition (see NOTE.md): for a tile of letter x with phase vector p (p_0 = top phase), let
 * pi_j = |u_j| mod 2 (j = 0..k-1).  The next sibling tile at the same level has phase vector p XOR pi.  Hence
 *   T_{k+1}[1][q,p] = (L(1+q,p), 1 | pi<<1)
 *   T_{k+1}[2][q,p] = (L(1+q,p) + L(1+q, p^pi_1), 1 | (pi_1 ^ pi_2)<<1)    (E_q(2) = (1+q)(1+q))
 * which enumerates all 2^{k+1} types of depth k in O(1) each.  Tables are kept to depth K (memory 16*2^K bytes);
 * depths n = K+m, m = 1..MT, are done by expanding the top m levels explicitly (word u_m) and walking the depth-K
 * tiles of its letters with p -> p ^ pi, with branch-and-bound on the per-letter maxima (minima).
 *
 * Output per depth n: max L, max/1.5^n, argmax type, max over a=1, min over a=2 types, argmin type.
 * Types are printed as a:gamma_0 gamma_1 ... gamma_{n-1}.
 * Build: gcc -O3 -march=native -fopenmp -o bin/tiles tiles.c -lm      Run: bin/tiles K MT
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef uint64_t ent; /* high 32: length, low 32: parity vector */
#define LEN(e) ((uint32_t)((e) >> 32))
#define PAR(e) ((uint32_t)(e))

static void prtype(int a, uint64_t g, int n) {
    printf("%d:", a);
    for (int j = 0; j < n; j++) putchar('0' + (int)((g >> j) & 1));
}

int main(int argc, char **argv) {
    int K = argc > 1 ? atoi(argv[1]) : 20;
    int MT = argc > 2 ? atoi(argv[2]) : 0;
    int domin = argc > 3 ? atoi(argv[3]) : 1;
    ent *T = malloc(sizeof(ent) * 2), *U;
    T[0] = (ent)1 << 32; T[1] = (ent)1 << 32; /* depth 0: letters 1,2, length 1, no parities */
    printf("# n maxL max/1.5^n argmax maxL(a=1)/1.5^n minL(a=2) min2/1.5^n argmin2 log2(max_n/max_{n-1})-log2(1.5)\n");
    double prevmax = 2;
    for (int k = 0; k <= K; k++) {
        uint64_t S = (uint64_t)1 << k;
        /* scan depth k */
        uint32_t mx1 = 0, mx2 = 0, mn2 = UINT32_MAX; uint64_t am = 0, an = 0;
        for (uint64_t p = 0; p < S; p++) {
            uint32_t l1 = LEN(T[p]), l2 = LEN(T[S + p]);
            if (l1 > mx1) mx1 = l1;
            if (l2 > mx2) { mx2 = l2; am = p; }
            if (l2 < mn2) { mn2 = l2; an = p; }
        }
        double s = pow(1.5, k);
        printf("%2d %u %.6f ", k, mx2, mx2 / s); prtype(2, am, k);
        printf(" %.6f %u %.6f ", mx1 / s, mn2, mn2 / s); prtype(2, an, k);
        printf(" %+.6f\n", k ? log2(mx2 / prevmax) - log2(1.5) : 0.0);
        prevmax = mx2;
        fflush(stdout);
        if (k == K) break;
        U = malloc(sizeof(ent) * 2 * 2 * S);
        if (!U) { fprintf(stderr, "oom at k=%d\n", k); return 1; }
        #pragma omp parallel for schedule(static)
        for (uint64_t p = 0; p < S; p++) {
            for (int q = 0; q < 2; q++) {
                ent e1 = T[(uint64_t)q * S + p];            /* letter 1+q */
                uint32_t pi1 = PAR(e1);
                ent e2 = T[(uint64_t)q * S + (p ^ pi1)];       /* second copy of letter 1+q */
                uint64_t idx = (uint64_t)q | (p << 1);
                U[idx] = ((ent)LEN(e1) << 32) | (1u | (pi1 << 1));
                U[2 * S + idx] = ((ent)(LEN(e1) + LEN(e2)) << 32) | (1u | ((pi1 ^ PAR(e2)) << 1));
            }
        }
        free(T); T = U;
    }
    /* extension: n = K + m */
    uint64_t S = (uint64_t)1 << K;
    uint32_t mxK[2] = {0, 0}, mnK[2] = {UINT32_MAX, UINT32_MAX};
    for (int x = 0; x < 2; x++) for (uint64_t p = 0; p < S; p++) {
        uint32_t l = LEN(T[x * S + p]);
        if (l > mxK[x]) mxK[x] = l;
        if (l < mnK[x]) mnK[x] = l;
    }
    for (int m = 1; m <= MT; m++) {
        int n = K + m;
        double s = pow(1.5, n);
        uint64_t best = 0, bestt = 0; int besta = 0;
        uint64_t bmin = UINT64_MAX, bmint = 0;
        for (int a = 2; a >= 2; a--) {
            for (int dir = 0; dir < 1 + domin * (a == 2); dir++) { /* dir 0: max, dir 1: min (a = 2 only) */
                for (uint64_t gt = 0; gt < ((uint64_t)1 << m); gt++) {
                    /* expand top m levels */
                    static unsigned char w[2][1 << 16];
                    int len = 1; w[0][0] = (unsigned char)a; int cur = 0;
                    for (int j = 0; j < m; j++) {
                        int letter = 1 + (int)((gt >> j) & 1), o = 0;
                        for (int i = 0; i < len; i++) {
                            for (int t = 0; t < w[cur][i]; t++) w[1 - cur][o++] = (unsigned char)letter;
                            letter = 3 - letter;
                        }
                        cur = 1 - cur; len = o;
                    }
                    unsigned char *u = w[cur];
                    /* suffix bounds */
                    uint64_t rb[1 << 16];
                    rb[len] = 0;
                    for (int i = len - 1; i >= 0; i--) rb[i] = rb[i + 1] + (dir == 0 ? mxK[u[i] - 1] : mnK[u[i] - 1]);
                    if (dir == 0 && rb[0] <= best) continue;
                    if (dir == 1 && rb[0] >= bmin) continue;
                    uint64_t lbest = dir == 0 ? best : bmin, lp = UINT64_MAX;
                    #pragma omp parallel
                    {
                        uint64_t tb = lbest, tp = UINT64_MAX;
                        #pragma omp for schedule(dynamic, 65536)
                        for (uint64_t p0 = 0; p0 < S; p0++) {
                            uint64_t sum = 0, p = p0; int i;
                            for (i = 0; i < len; i++) {
                                ent e = T[(uint64_t)(u[i] - 1) * S + p];
                                sum += LEN(e);
                                if (dir == 0 ? (sum + rb[i + 1] <= tb) : (sum + rb[i + 1] >= tb)) break;
                                p ^= PAR(e);
                            }
                            if (i == len) { tb = sum; tp = p0; }
                        }
                        #pragma omp critical
                        {
                            if (tp != UINT64_MAX && (dir == 0 ? tb > lbest : tb < lbest)) { lbest = tb; lp = tp; }
                        }
                    }
                    if (lp != UINT64_MAX) {
                        if (dir == 0) { best = lbest; bestt = gt | (lp << m); besta = a; }
                        else { bmin = lbest; bmint = gt | (lp << m); }
                    }
                }
            }
            if (a == 2) {
                printf("%2d %lu %.6f ", n, (unsigned long)best, best / s); prtype(besta, bestt, n);
            }
        }
        /* a = 1 max equals max at depth n-1 over a=2 types (E_1(1) = 2); print the a=2 max only */
        printf(" - %lu %.6f ", (unsigned long)bmin, bmin / s); prtype(2, bmint, n);
        printf(" %+.6f\n", log2(best / prevmax) - log2(1.5));
        prevmax = best;
        fflush(stdout);
    }
    return 0;
}
