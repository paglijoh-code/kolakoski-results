/* delta2.c -- F_j = max over depth-j types of delta(u_t) = #2 - #1 of the tile (Chvatal's f_{j+1}: max single-edge
 * excess in G_{j+1}), for j <= K + MT.  Table entries pack parity (bits 0-31), length (32-51), delta (52-63, signed).
 * delta is additive over child tiles exactly like the length.  Depths K+m are done by expanding the top m levels
 * (no pruning).  Build: gcc -O3 -march=native -fopenmp -o bin/delta2 delta2.c -lm   Run: bin/delta2 27 3
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t ent;
#define PAR(e) ((uint32_t)(e))
#define LEN(e) ((uint32_t)(((e) >> 32) & 0xFFFFF))
#define DEL(e) ((int)((int64_t)(e) >> 52))
static ent mk(uint32_t par, uint32_t len, int del) {
    return (ent)par | ((ent)len << 32) | ((ent)(uint64_t)(int64_t)del << 52);
}
int main(int argc, char **argv) {
    int K = argc > 1 ? atoi(argv[1]) : 20, MT = argc > 2 ? atoi(argv[2]) : 0;
    ent *T = malloc(sizeof(ent) * 2), *U;
    T[0] = mk(0, 1, -1); T[1] = mk(0, 1, 1);
    printf("# j  F_j=max delta  min delta  F_j/1.5^j  F_j^(1/j)\n");
    for (int k = 0;; k++) {
        uint64_t S = (uint64_t)1 << k;
        int mx = -100000, mn = 100000;
        for (uint64_t i = 0; i < 2 * S; i++) { int d = DEL(T[i]); if (d > mx) mx = d; if (d < mn) mn = d; }
        printf("%2d %d %d %.6f %.5f\n", k, mx, mn, mx / pow(1.5, k), k ? pow(mx, 1.0 / k) : 0); fflush(stdout);
        if (k == K) break;
        U = malloc(sizeof(ent) * 4 * S);
        #pragma omp parallel for
        for (uint64_t p = 0; p < S; p++) for (int q = 0; q < 2; q++) {
            ent e1 = T[(uint64_t)q * S + p]; uint32_t pi1 = PAR(e1);
            ent e2 = T[(uint64_t)q * S + (p ^ pi1)];
            uint64_t idx = (uint64_t)q | (p << 1);
            U[idx] = mk(1u | (pi1 << 1), LEN(e1), DEL(e1));
            U[2 * S + idx] = mk(1u | ((pi1 ^ PAR(e2)) << 1), LEN(e1) + LEN(e2), DEL(e1) + DEL(e2));
        }
        free(T); T = U;
    }
    uint64_t S = (uint64_t)1 << K;
    for (int m = 1; m <= MT; m++) {
        int best = -100000;
        for (int a = 1; a <= 2; a++) for (uint64_t gt = 0; gt < ((uint64_t)1 << m); gt++) {
            unsigned char w[2][4096]; int len = 1, cur = 0; w[0][0] = (unsigned char)a;
            for (int j = 0; j < m; j++) {
                int letter = 1 + (int)((gt >> j) & 1), o = 0;
                for (int i = 0; i < len; i++) { for (int t = 0; t < w[cur][i]; t++) w[1 - cur][o++] = (unsigned char)letter; letter = 3 - letter; }
                cur = 1 - cur; len = o;
            }
            unsigned char *u = w[cur];
            int lb = -100000;
            #pragma omp parallel for reduction(max:lb)
            for (uint64_t p0 = 0; p0 < S; p0++) {
                uint64_t p = p0; int s = 0;
                for (int i = 0; i < len; i++) { ent e = T[(uint64_t)(u[i] - 1) * S + p]; s += DEL(e); p ^= PAR(e); }
                if (s > lb) lb = s;
            }
            if (lb > best) best = lb;
        }
        int j = K + m;
        printf("%2d %d %d %.6f %.5f\n", j, best, -best, best / pow(1.5, j), pow(best, 1.0 / j)); fflush(stdout);
    }
    return 0;
}
