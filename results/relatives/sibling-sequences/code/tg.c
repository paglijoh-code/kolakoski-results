#define _GNU_SOURCE
/* tg.c: generator and tail tools for twisted self-reading rules.
 * Written from the census convention:
 *   state q_1 = 0, next state d[q][a] from dtab bit (2q + a - 1); positions 1-based; when the read
 *   position i equals W+1 (letter not yet written) the read letter is 1 if w[q][1] starts with 1, else 2 if
 *   w[q][2] starts with 2, else the rule is INVALID.
 * Input lines: tag w01 w02 w11 w12 [dtab]   (dtab default 3; words over {1,2}, length <= 8; '#' lines skipped;
 *              a line "tag a,b/c,d" is also accepted).
 * Modes:
 *   tg scan N A L [Kfile]   per rule: status, period (<=3000 on [N/2,N]), max run on the first min(N,3e5)
 *                           letters, min-hashes of the length-L factors of x and of its complement over [A, N-L];
 *                           with Kfile (raw bytes 1/2 of K), also the K-tail test (see ktail()).
 *   tg dump N file          writes the first N letters of each rule (one rule) to file as bytes 1/2.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>


static char W[2][3][16];
static int D[2][3];
static uint8_t *X;
static long NMAX;

static int gen(long N) {
    long w = 0, i = 1; int q = 0;
    while (w < N) {
        int a;
        if (i == w + 1) {
            if (W[q][1][0] == '1') a = 1; else if (W[q][2][0] == '2') a = 2; else return -1;
        } else a = X[i];
        const char *s = W[q][a];
        for (int k = 0; s[k] && w < NMAX; k++) X[++w] = (uint8_t)(s[k] - '0');
        q = D[q][a];
        i++;
    }
    return 0;
}

static long period_of(long n, long pmax) {
    long lo = n / 2;
    for (long p = 1; p <= pmax; p++) {
        long j;
        for (j = lo; j + p <= n; j++) if (X[j] != X[j + p]) break;
        if (j + p > n) return p;
    }
    return 0;
}

static inline uint64_t mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* min over the length-L factors of x[A..N] that occur at least FT times (env TG_FT, default 1) of mix(hash), for x
 * (m0) and for its complement (m1).  With FT > 1 the minimum is taken over frequent factors only, so that a
 * factor seen near one edge of the window cannot decide the value (tail-equivalent words then agree). */
static uint64_t *HK, *HB; static uint32_t *HC; static long HCAP;
static void minhash(long N, long A, int L, uint64_t *m0, uint64_t *m1) {
    const uint64_t B = 1000003ULL;
    long FT = getenv("TG_FT") ? atol(getenv("TG_FT")) : 1;
    long n = N - L + 1 - A + 1, cap = 1; while (cap < 2 * n) cap <<= 1;
    if (cap > HCAP) { HCAP = cap; HK = realloc(HK, cap * 8); HB = realloc(HB, cap * 8); HC = realloc(HC, cap * 4); }
    memset(HC, 0, cap * 4);
    uint64_t BL = 1; for (int k = 0; k < L - 1; k++) BL *= B;
    uint64_t h0 = 0, h1 = 0;
    for (int k = 0; k < L - 1; k++) { h0 = h0 * B + X[A + k]; h1 = h1 * B + (3 - X[A + k]); }
    for (long j = A; j + L - 1 <= N; j++) {
        if (j > A) { h0 -= X[j - 1] * BL; h1 -= (3 - X[j - 1]) * BL; }
        h0 = h0 * B + X[j + L - 1]; h1 = h1 * B + (3 - X[j + L - 1]);
        uint64_t a = mix(h0), b = mix(h1);
        long pos = a & (cap - 1);
        while (HC[pos] && HK[pos] != a) pos = (pos + 1) & (cap - 1);
        if (!HC[pos]) { HK[pos] = a; HB[pos] = b; }
        HC[pos]++;
    }
    for (long ft = FT; ft >= 1; ft = (ft == 1 ? 0 : 1)) {
        *m0 = *m1 = ~0ULL; int any = 0;
        for (long p = 0; p < cap; p++) if (HC[p] >= ft) { any = 1; if (HK[p] < *m0) *m0 = HK[p]; if (HB[p] < *m1) *m1 = HB[p]; }
        if (any) return;
    }
}

/* K-tail test: is x[A..N] = K[A+c .. N+c] or = complement(K)[...] for some c?  The window x[A..A+99] is
 * searched in K[1..NK] (and in its complement); every occurrence is extended forward to N and backward to
 * find the transient n0 (first position from which x agrees with the shifted K up to N). */
static uint8_t *KS, *KC; static long NK;
static void ktail(long N, long A, char *out) {
    out[0] = 0;
    const int WL = 100;
    for (int cmp = 0; cmp < 2; cmp++) {
        uint8_t *R = cmp ? KC : KS;
        uint8_t *p = R + 1;
        int found = 0;
        while (1) {
            p = memmem(p, (R + NK + 1) - p, X + A, WL);
            if (!p) break;
            long pos = p - R;           /* x[A] = R[pos] */
            long c = pos - A;
            if (N + c <= NK) {
                long n;
                for (n = A; n <= N; n++) if (X[n] != R[n + c]) break;
                if (n > N) {
                    long n0 = A;
                    while (n0 - 1 >= 1 && n0 - 1 + c >= 1 && X[n0 - 1] == R[n0 - 1 + c]) n0--;
                    char buf[96];
                    sprintf(buf, " %s c=%ld from=%ld", cmp ? "Kbar" : "K", c, n0);
                    strcat(out, buf);
                    if (++found >= 3) break;
                }
            }
            p++;
        }
    }
    if (!out[0]) strcpy(out, " none");
}

static int parse(char *line, char *tag) {
    char a[4][16]; int dtab = 3;
    if (line[0] == '#' || line[0] == '\n') return 0;
    int n = sscanf(line, "%63s %15s %15s %15s %15s %d", tag, a[0], a[1], a[2], a[3], &dtab);
    if (n < 5) {
        char r[64];
        if (sscanf(line, "%63s %63s", tag, r) == 2 && sscanf(r, "%15[12],%15[12]/%15[12],%15[12]", a[0], a[1], a[2], a[3]) == 4) dtab = 3;
        else return 0;
    } else if (n == 5) dtab = 3;
    for (int t = 0; t < 4; t++) for (char *s = a[t]; *s; s++) if (*s != '1' && *s != '2') return 0;
    strcpy(W[0][1], a[0]); strcpy(W[0][2], a[1]); strcpy(W[1][1], a[2]); strcpy(W[1][2], a[3]);
    D[0][1] = dtab & 1; D[0][2] = (dtab >> 1) & 1; D[1][1] = (dtab >> 2) & 1; D[1][2] = (dtab >> 3) & 1;
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: tg scan N A L [Kfile] | tg dump N file\n"); return 1; }
    char line[512], tag[64];
    if (!strcmp(argv[1], "dump")) {
        long N = atol(argv[2]); NMAX = N + 64; X = malloc(NMAX + 16);
        if (!fgets(line, sizeof line, stdin) || !parse(line, tag)) return 1;
        if (gen(N) < 0) { fprintf(stderr, "INVALID\n"); return 2; }
        FILE *f = fopen(argv[3], "wb"); fwrite(X + 1, 1, N, f); fclose(f);
        return 0;
    }
    long N = atol(argv[2]), A = atol(argv[3]); int L = atoi(argv[4]);
    NMAX = N + 64; X = malloc(NMAX + 16);
    if (argc > 5) {
        FILE *f = fopen(argv[5], "rb"); fseek(f, 0, SEEK_END); NK = ftell(f); fseek(f, 0, SEEK_SET);
        KS = malloc(NK + 2); KC = malloc(NK + 2);
        if (fread(KS + 1, 1, NK, f) != (size_t)NK) return 1;
        fclose(f);
        for (long k = 1; k <= NK; k++) KC[k] = 3 - KS[k];
    }
    while (fgets(line, sizeof line, stdin)) {
        if (!parse(line, tag)) continue;
        printf("%s %s %s %s %s ", tag, W[0][1], W[0][2], W[1][1], W[1][2]);
        if (gen(N) < 0) { printf("INVALID\n"); continue; }
        long n3 = N < 300000 ? N : 300000;
        long p = period_of(n3, 3000), pN = period_of(N, 3000);
        long mrun = 1, cur = 1;
        for (long k = 2; k <= n3; k++) { if (X[k] == X[k - 1]) { if (++cur > mrun) mrun = cur; } else cur = 1; }
        long mrunN = mrun; cur = 1;
        for (long k = 2; k <= N; k++) { if (X[k] == X[k - 1]) { if (++cur > mrunN) mrunN = cur; } else cur = 1; }
        long n2 = 0; for (long k = 1; k <= N; k++) n2 += (X[k] == 2);
        uint64_t m0, m1; minhash(N, A, L, &m0, &m1);
        printf("per3=%ld perN=%ld mrun3=%ld mrunN=%ld d2=%.6f mh=%016llx,%016llx", p, pN, mrun, mrunN, (double)n2 / N,
               (unsigned long long)m0, (unsigned long long)m1);
        if (KS) { char kt[400]; ktail(N, A, kt); printf(" kt:%s", kt); }
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
