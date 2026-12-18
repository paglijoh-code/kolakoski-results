/* seq.h -- sequence generators and range-max queries.
 *
 * Two rule families:
 *   'H' height-driven: block i = f(x_i, d(i-1) mod k).  K is k = 2, f(1,0)=1, f(1,1)=2, f(2,0)=11, f(2,1)=22.
 *       These satisfy hypothesis (E) of the note: the expansion of a word depends only on the word and on the
 *       height at its start.
 *   'T' twisted two-state: block i = w(q_i, x_i), q_1 = 0,
 *       q_{i+1} = q_i ^ chi(x_i).  R* = 12,2/21,1 with chi = (0,1) (swap on 2).
 * At a catch-up (reader i = writer W + 1) the read letter must be the first letter of the block it produces;
 * if both letters qualify, `pref` decides.
 * x[1..N] letters in {1,2}; d[0..N] with d(n) = #2 - #1 in x[1..n].
 * After generation we verify that every block end equals (3n + s d(n))/2, where s = +1 if |block(1)| = 1 and
 * |block(2)| = 2, s = -1 if the lengths are swapped (s = 0: lengths not a bijection {1,2} -> {1,2}).
 */
#ifndef REFK_SEQ_H
#define REFK_SEQ_H
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>

typedef struct {
    char type;               /* 'H' or 'T' */
    int k;                   /* H: modulus of the height */
    char f[3][16][8];        /* H: f[a][r], r in [0,k) */
    char w[2][3][8];         /* T: w[q][a] */
    int chi[3];              /* T */
    int pref;                /* catch-up preference */
    char tag[64];
} rule_t;

static void die(const char *m) { fprintf(stderr, "fatal: %s\n", m); exit(1); }

static void *xmalloc(size_t n) { void *p = malloc(n); if (!p) die("out of memory"); return p; }

static rule_t rule_K(void) {
    rule_t r; memset(&r, 0, sizeof r);
    r.type = 'H'; r.k = 2; r.pref = 1; strcpy(r.tag, "K");
    strcpy(r.f[1][0], "1"); strcpy(r.f[1][1], "2"); strcpy(r.f[2][0], "11"); strcpy(r.f[2][1], "22");
    return r;
}

static rule_t rule_T(const char *tag, const char *w01, const char *w02, const char *w11, const char *w12,
                     int chi1, int chi2) {
    rule_t r; memset(&r, 0, sizeof r);
    r.type = 'T'; r.pref = 1; snprintf(r.tag, sizeof r.tag, "%s", tag);
    strcpy(r.w[0][1], w01); strcpy(r.w[0][2], w02); strcpy(r.w[1][1], w11); strcpy(r.w[1][2], w12);
    r.chi[1] = chi1; r.chi[2] = chi2;
    return r;
}

static rule_t rule_Rstar(void) { return rule_T("Rstar", "12", "2", "21", "1", 0, 1); }

static inline int imod(long a, int k) { long r = a % k; return (int)(r < 0 ? r + k : r); }

/* lengths: returns s as described above, using the block lengths of the rule */
static int rule_sign(const rule_t *r) {
    int l1 = -1, l2 = -1;
    if (r->type == 'H') {
        for (int q = 0; q < r->k; q++) {
            int a = (int)strlen(r->f[1][q]), b = (int)strlen(r->f[2][q]);
            if (l1 < 0) { l1 = a; l2 = b; }
            if (a != l1 || b != l2) return 0;
        }
    } else {
        l1 = (int)strlen(r->w[0][1]); l2 = (int)strlen(r->w[0][2]);
        if ((int)strlen(r->w[1][1]) != l1 || (int)strlen(r->w[1][2]) != l2) return 0;
    }
    if (l1 == 1 && l2 == 2) return 1;
    if (l1 == 2 && l2 == 1) return -1;
    return 0;
}

/* Generate N letters into x[1..N] (x must hold N + 8).  If S != NULL, S[i] = state (T) or height class (H) at
 * which read i happens, for i up to the number of reads.  Returns number of reads performed, or -1 if the
 * fixed point does not exist (catch-up with no consistent letter). */
static long gen(const rule_t *r, long N, uint8_t *x, uint8_t *S) {
    long W = 0, i = 1; long h = 0; int q = 0;
    while (W < N) {
        const char *blk[3];
        if (r->type == 'H') { int c = imod(h, r->k); blk[1] = r->f[1][c]; blk[2] = r->f[2][c]; if (S) S[i] = (uint8_t)c; }
        else { blk[1] = r->w[q][1]; blk[2] = r->w[q][2]; if (S) S[i] = (uint8_t)q; }
        int a;
        if (i == W + 1) {
            int c1 = blk[1][0] == '1', c2 = blk[2][0] == '2';
            if (c1 && c2) a = r->pref; else if (c1) a = 1; else if (c2) a = 2; else return -1;
        } else a = x[i];
        for (const char *p = blk[a]; *p; p++) { if (W < N + 7) x[++W] = (uint8_t)(*p - '0'); }
        h += (a == 2) ? 1 : -1;
        if (r->type == 'T') q ^= r->chi[a];
        i++;
    }
    return i - 1;
}

/* height array d[0..N] */
static int32_t *heights(const uint8_t *x, long N) {
    int32_t *d = xmalloc(sizeof(int32_t) * (N + 1));
    d[0] = 0;
    for (long n = 1; n <= N; n++) d[n] = d[n - 1] + (x[n] == 2 ? 1 : -1);
    return d;
}

/* verify block ends: P(n) = (3n + s d(n))/2 for every read n whose block lies within [1,N].
 * Returns the number of failures; *nreads_checked set. */
static long verify_P(const rule_t *r, const uint8_t *x, const int32_t *d, long N, int s, long *checked) {
    long W = 0, fails = 0, cnt = 0; long h = 0; int q = 0;
    for (long i = 1; ; i++) {
        const char *b;
        if (r->type == 'H') b = r->f[x[i]][imod(h, r->k)]; else b = r->w[q][x[i]];
        long len = (long)strlen(b);
        if (W + len > N) break;
        for (long t = 0; t < len; t++) if (x[W + 1 + t] != (uint8_t)(b[t] - '0')) fails++;
        W += len;
        h += (x[i] == 2) ? 1 : -1;
        if (r->type == 'T') q ^= r->chi[x[i]];
        if (2 * W != 3 * i + s * (long)d[i]) fails++;
        cnt++;
    }
    if (checked) *checked = cnt;
    return fails;
}

/* P(n) = (3n + s d(n))/2 (valid for the bijective-length rules) */
static inline long Pmap(const int32_t *d, int s, long n) { return (3 * n + s * (long)d[n]) / 2; }

/* ---------- block sparse table range max over d[0..n] ---------- */
#define RB 64
typedef struct { const int32_t *d; long n, nb; int lev; int32_t **st; } rmq_t;

static void rmq_build(rmq_t *r, const int32_t *d, long n) {
    r->d = d; r->n = n; r->nb = n / RB + 1;
    int lev = 1; while ((1L << lev) <= r->nb) lev++;
    r->lev = lev; r->st = xmalloc(sizeof(int32_t *) * lev);
    r->st[0] = xmalloc(sizeof(int32_t) * r->nb);
    for (long b = 0; b < r->nb; b++) {
        int32_t m = INT32_MIN; long lo = b * RB, hi = lo + RB - 1; if (hi > n) hi = n;
        for (long t = lo; t <= hi; t++) if (d[t] > m) m = d[t];
        r->st[0][b] = m;
    }
    for (int k = 1; k < lev; k++) {
        long len = r->nb - (1L << k) + 1; if (len < 1) len = 1;
        r->st[k] = xmalloc(sizeof(int32_t) * len);
        for (long b = 0; b < len; b++) {
            int32_t u = r->st[k - 1][b], v = (b + (1L << (k - 1)) < r->nb) ? r->st[k - 1][b + (1L << (k - 1))] : INT32_MIN;
            r->st[k][b] = u > v ? u : v;
        }
    }
}

static inline int32_t rmq(const rmq_t *r, long l, long h) {   /* inclusive, 0 <= l <= h <= n */
    if (l < 0) l = 0;
    if (h > r->n) die("rmq beyond array");
    const int32_t *d = r->d; int32_t m = INT32_MIN;
    long bl = l / RB, bh = h / RB;
    if (bh - bl <= 1) { for (long t = l; t <= h; t++) if (d[t] > m) m = d[t]; return m; }
    for (long t = l; t < (bl + 1) * RB; t++) if (d[t] > m) m = d[t];
    for (long t = bh * RB; t <= h; t++) if (d[t] > m) m = d[t];
    long a = bl + 1, b = bh - 1; int k = 63 - __builtin_clzl((unsigned long)(b - a + 1));
    int32_t u = r->st[k][a], v = r->st[k][b - (1L << k) + 1];
    if (u > m) m = u;
    if (v > m) m = v;
    return m;
}

static inline int v2(long a) { if (a == 0) return 99; return __builtin_ctzl((unsigned long)(a < 0 ? -a : a)); }

#endif
