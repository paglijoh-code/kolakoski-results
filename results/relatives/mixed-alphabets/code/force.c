/* Does every two-sided smooth sequence over {1,b} contain the word B_D?  Exact and finite; NOTE.md, section 4.
   usage: force D top b0 b1 [v]      every even b with b0 <= b <= b1, heights up to top (top > D)
   A string of n letters is a number with n binary digits, first letter first; digit 1 is the letter b, digit 0 the letter 1.
   A state (c;p) of height l has the number c*2^l + p.  It is good if p = b...b (l = D) or if one of the states (3) of the note is good (l > D).
   Printed: the least height at which all states are good, for each class of b.  v: also the number of states not good, by height.
   m holds four tables on strings of length l-1, one after the other: g_1, g_b and their b-th powers.  With 2^(l-1) added in the
   first and in the third table, m is the list of the two tables g_1, g_b for length l; this is the formula (4) of the note. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int main(int argc, char **argv) {
    if (argc < 5) return 1;
    int D = atoi(argv[1]), top = atoi(argv[2]), v = argc > 5;
    uint32_t b0 = atoi(argv[3]), b1 = atoi(argv[4]);
    size_t H = (size_t)1 << (top-1);
    uint32_t *m = malloc(4*H*sizeof *m), *cyc = malloc(H*sizeof *cyc);
    unsigned char *good = malloc(4*H), *next = malloc(4*H), *t;
    long count[4][64] = {{0}};
    if (!m || !cyc || !good || !next) return 1;
    for (uint32_t b = b0; b <= b1; b += 2) {
        int least = 0;
        m[0] = m[1] = 0;                                              /* the empty string */
        for (int l = 1; l <= top && !least; l++) {
            uint32_t N = (uint32_t)1 << (l-1);                        /* strings of length l-1 */
            for (uint32_t i = 0; i < 2; i++) {
                uint32_t *g = m + (size_t)i*N, *pw = m + (size_t)(2+i)*N;
                unsigned char *same = good + (size_t)i*N, *other = good + (size_t)(1-i)*N;
                memset(pw, 255, N*sizeof *pw);
                for (uint32_t s = 0; s < N; s++) {
                    if (pw[s] != UINT32_MAX) continue;
                    uint32_t n = 0, u = s, w, r;
                    do { cyc[n++] = u; u = g[u]; } while (u != s);    /* the cycle of s under g_i */
                    w = b < n ? b : n; r = b % n;
                    long in = 0;                                      /* good states among j = 0..b-1 */
                    if (l > D) for (uint32_t j = 0; j < w; j++) in += same[cyc[j]];
                    for (uint32_t j = 0; j < n; j++) {
                        u = cyc[j]; pw[u] = cyc[(j+r) % n];
                        if (l <= D) continue;
                        next[(size_t)i*N + u] = same[u] || other[g[u]];                  /* c = 1 */
                        next[(size_t)(2+i)*N + u] = in > 0 || other[pw[u]];              /* c = b */
                        in += same[cyc[(j+w) % n]] - same[u];
                    }
                }
            }
            if (l == D) for (size_t p = 0; p < 4*(size_t)N; p++) next[p] = p % (2*N) == 2*N-1;
            if (l >= D) {
                long bad = 0;
                t = good; good = next; next = t;
                for (size_t p = 0; p < 4*(size_t)N; p++) bad += !good[p];
                if (v) printf("b %u D %d height %d: %ld states not good\n", b, D, l, bad);
                if (!bad) least = l;
            }
            for (uint32_t u = 0; u < N; u++) { m[u] += N; m[2*(size_t)N + u] += N; }
        }
        count[b == 2 ? 0 : b % 4 == 2 ? 1 : b % 8 == 4 ? 2 : 3][least]++;
    }
    const char *name[4] = {"b = 2", "b = 2 mod 4, b >= 6", "b = 4 mod 8", "b = 0 mod 8"};
    for (int k = 0; k < 4; k++) for (int l = 0; l < 64; l++) if (count[k][l]) {
        printf("D = %d, %s (%ld values up to %u): ", D, name[k], count[k][l], b1);
        if (l) printf("all states good at height %d\n", l); else printf("not all states good up to height %d\n", top);
    }
    return 0;
}
