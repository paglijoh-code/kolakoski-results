/* code.c -- numerical test of Lemma 5 (injectivity of the chunk code) and Lemma 6 (counting) on K and on a twisted two-state rule.
 *
 * For a chunk of T = 2^I consecutive starts c..c+T-1, with L = 3m:
 *   C_j = [P^j(c), P^j(c+T+L)],  J_j(x) = [P^j(x), P^j(x+L)],  a_j(x) = max_{C_j} d - max_{J_j(x)} d  (j < I),
 *   code(x) = (word x(x, x+L], a_0(x), ..., a_{I-1}(x)).
 * Checks, per chunk:
 *   (i)   injectivity: number of pairs x != x' with equal codes (Lemma 5 predicts 0 under (E));
 *   (ii)  the sharper form: for every pair with equal level-0 words, J* = first level with a_j(x) != a_j(x')
 *         satisfies J* <= v2(x'-x)  (proof of Lemma 5, Remark 5'), and along levels j < J* the heights agree and
 *         P^j(x') - P^j(x) = (3/2)^j (x'-x) exactly; the level-j words are compared letter by letter for the
 *         first SAMPLE pairs of each chunk;
 *   (iii) counting: S = sum_x sum_j a_j(x) against T I / 32, and the number of starts with total <= I/16;
 *   (iv)  for two-state rules (R*): for colliding pairs, the first level at which the read states differ.
 * usage: code RULE N m I [maxchunks] [pref]   (pref: catch-up preference for H rules, default 1)
 *   RULE = K | Rstar | H<k>/<f1 list>/<f2 list>, e.g. H2/1,2/11,22 (this is K).
 */
#include "seq.h"

#define SAMPLE 200

static rule_t parse_rule(const char *s) {
    if (!strcmp(s, "K")) return rule_K();
    if (!strcmp(s, "Rstar")) return rule_Rstar();
    rule_t r; memset(&r, 0, sizeof r);
    if (s[0] != 'H') die("rule must be K, Rstar or H<k>/../..");
    r.type = 'H'; r.pref = 1; snprintf(r.tag, sizeof r.tag, "%s", s);
    char buf[256]; snprintf(buf, sizeof buf, "%s", s + 1);
    char *p1 = strchr(buf, '/'); if (!p1) die("bad H rule"); *p1++ = 0;
    char *p2 = strchr(p1, '/'); if (!p2) die("bad H rule"); *p2++ = 0;
    r.k = atoi(buf);
    char *tok; int q = 0;
    for (tok = strtok(p1, ","); tok && q < 16; tok = strtok(NULL, ",")) strcpy(r.f[1][q++], tok);
    if (q != r.k) die("f1 list length != k");
    q = 0;
    for (tok = strtok(p2, ","); tok && q < 16; tok = strtok(NULL, ",")) strcpy(r.f[2][q++], tok);
    if (q != r.k) die("f2 list length != k");
    return r;
}

static int I_g;               /* for qsort */
static int32_t *A_g;
static uint64_t *Wd_g;
static int cmp_code(const void *pa, const void *pb) {
    int a = *(const int *)pa, b = *(const int *)pb;
    if (Wd_g[a] != Wd_g[b]) return Wd_g[a] < Wd_g[b] ? -1 : 1;
    for (int j = 0; j < I_g; j++) {
        int32_t u = A_g[(long)a * I_g + j], v = A_g[(long)b * I_g + j];
        if (u != v) return u < v ? -1 : 1;
    }
    return a < b ? -1 : (a > b);
}

int main(int argc, char **argv) {
    if (argc < 5) die("usage: code RULE N m I [maxchunks]");
    rule_t R = parse_rule(argv[1]);
    long N = atol(argv[2]); int m = atoi(argv[3]); int I = atoi(argv[4]);
    long maxchunks = argc > 5 ? atol(argv[5]) : 1000000;
    if (argc > 6) R.pref = atoi(argv[6]);
    int L = 3 * m; long T = 1L << I;
    if (L > 63) die("L = 3m must be <= 63 (word packed in 64 bits)");
    uint8_t *x = xmalloc(N + 16);
    long reads = gen(&R, N, x, NULL);
    if (reads < 0) die("no fixed point");
    int s = rule_sign(&R); if (s == 0) die("block lengths are not a bijection {1,2}->{1,2}");
    int32_t *d = heights(x, N);
    long checked; long pf = verify_P(&R, x, d, N, s, &checked);
    if (pf) die("P identity failed");
    uint8_t *S = NULL;
    if (R.type == 'T') { S = xmalloc(N + 2); S[1] = 0; for (long i = 1; i <= N; i++) S[i + 1] = S[i] ^ (uint8_t)R.chi[x[i]]; }
    rmq_t Q; rmq_build(&Q, d, N);
    printf("# code: rule=%s N=%ld m=%d L=%d I=%d T=%ld s=%+d (P identity verified at %ld block ends)\n",
           R.tag, N, m, L, I, T, s, checked);

    long *pos = xmalloc(sizeof(long) * (size_t)I * (T + L + 1));   /* pos[j*(T+L+1) + t] = P^j(c+t) */
    int32_t *A = xmalloc(sizeof(int32_t) * (size_t)T * I);
    uint64_t *Wd = xmalloc(sizeof(uint64_t) * T);
    int *idx = xmalloc(sizeof(int) * T);
    long tot_chunks = 0, tot_coll = 0, tot_pairs = 0, tot_viol = 0, tot_sharp = 0, tot_chain_bad = 0,
         tot_word_cmp = 0, tot_word_bad = 0, Jhist[64] = {0}, slack_hist[64] = {0};
    long state_first[64] = {0}, state_mod4_bad = 0, state_none = 0, coll_v_hist[64] = {0}, state_at_v1 = 0;
    double min_ratio = 1e300; long min_ratio_chunk = -1, max_low = 0;
    long W1 = T + L + 1;
    for (long ch = 0; ch < maxchunks; ch++) {
        long c = ch * T;
        int fits = 1;
        for (long t = 0; t < W1; t++) pos[t] = c + t;
        for (int j = 1; j < I && fits; j++)
            for (long t = 0; t < W1; t++) {
                long p = pos[(j - 1) * W1 + t];
                if (p > N) { fits = 0; break; }
                pos[j * W1 + t] = Pmap(d, s, p);
            }
        if (!fits || pos[(I - 1) * W1 + W1 - 1] > N) break;
        for (int j = 0; j < I; j++) {
            const long *pj = pos + (long)j * W1;
            int32_t Mj = rmq(&Q, pj[0], pj[W1 - 1]);
            for (long t = 0; t < T; t++) A[t * I + j] = Mj - rmq(&Q, pj[t], pj[t + L]);
        }
        long low = 0; double sumA = 0;
        for (long t = 0; t < T; t++) {
            uint64_t w = 0;
            for (int k = 1; k <= L; k++) w = (w << 1) | (uint64_t)(x[c + t + k] - 1);
            Wd[t] = w; idx[t] = (int)t;
            long tt = 0; for (int j = 0; j < I; j++) tt += A[t * I + j];
            sumA += tt; if (16 * tt <= I) low++;
        }
        double ratio = sumA / ((double)T * I / 32.0);
        if (ratio < min_ratio) { min_ratio = ratio; min_ratio_chunk = ch; }
        if (low > max_low) max_low = low;
        I_g = I; A_g = A; Wd_g = Wd;
        qsort(idx, T, sizeof(int), cmp_code);
        long coll = 0;
        for (long u = 1; u < T; u++) {
            int a = idx[u - 1], b = idx[u];
            if (Wd[a] == Wd[b] && !memcmp(A + (long)a * I, A + (long)b * I, sizeof(int32_t) * I)) {
                coll++;
                if (S) {   /* first level with different read states, and its distance mod 4 */
                    int lo = a < b ? a : b, hi = a < b ? b : a, jf = -1;
                    for (int j = 0; j < I; j++) {
                        long p = pos[(long)j * W1 + lo], q = pos[(long)j * W1 + hi];
                        if (S[p + 1] != S[q + 1]) { jf = j; if (((q - p) % 4 + 4) % 4 != 2 || d[p] != d[q]) state_mod4_bad++; break; }
                    }
                    if (jf < 0) state_none++; else state_first[jf]++;
                    int vv = v2(hi - lo); coll_v_hist[vv < 63 ? vv : 63]++;
                    if (jf >= 0 && jf == vv - 1) state_at_v1++;
                }
            }
        }
        tot_coll += coll;
        /* pair analysis within equal-word groups */
        long samp = 0;
        for (long u = 0; u < T; ) {
            long e = u; while (e < T && Wd[idx[e]] == Wd[idx[u]]) e++;
            for (long p1 = u; p1 < e; p1++) for (long p2 = p1 + 1; p2 < e; p2++) {
                int a = idx[p1], b = idx[p2]; int lo = a < b ? a : b, hi = a < b ? b : a;
                int J = 0; while (J < I && A[(long)lo * I + J] == A[(long)hi * I + J]) J++;
                int v = v2(hi - lo);
                tot_pairs++; Jhist[J]++;
                if (J > v) tot_viol++; else { if (J == v) tot_sharp++; slack_hist[v - J < 63 ? v - J : 63]++; }
                /* chain along levels 0..J-1: heights equal and exact 3/2 distance */
                long dist = hi - lo; int ok = 1;
                for (int j = 0; j < J && j < I; j++) {
                    long p = pos[(long)j * W1 + lo], q = pos[(long)j * W1 + hi];
                    if (q - p != dist || d[p] != d[q]) { ok = 0; break; }
                    if (dist % 2) { ok = 0; break; }
                    dist = dist / 2 * 3;
                }
                if (!ok && !S) tot_chain_bad++;
                if (!S && samp < SAMPLE && J > 0) {   /* compare words at every level j <= min(J, I-1) */
                    samp++;
                    for (int j = 0; j <= J && j < I; j++) {
                        long p = pos[(long)j * W1 + lo], q = pos[(long)j * W1 + hi];
                        long len = pos[(long)j * W1 + lo + L] - p, len2 = pos[(long)j * W1 + hi + L] - q;
                        tot_word_cmp++;
                        if (len != len2 || memcmp(x + p + 1, x + q + 1, (size_t)len)) tot_word_bad++;
                    }
                }
            }
            u = e;
        }
        tot_chunks++;
    }
    printf("chunks=%ld  collisions(equal codes, x!=x')=%ld\n", tot_chunks, tot_coll);
    printf("pairs with equal level-0 word=%ld  violations of J*<=v2(x'-x)=%ld  sharp (J*=v2)=%ld\n",
           tot_pairs, tot_viol, tot_sharp);
    printf("J* histogram:"); for (int j = 0; j <= I; j++) printf(" %d:%ld", j, Jhist[j]); printf("\n");
    printf("slack v2-J* histogram:"); for (int j = 0; j < 20; j++) if (slack_hist[j]) printf(" %d:%ld", j, slack_hist[j]); printf("\n");
    if (!S) printf("chain checks (equal heights, exact 3/2 distance at levels < J*): failures=%ld; level-word comparisons=%ld, mismatches=%ld\n",
                   tot_chain_bad, tot_word_cmp, tot_word_bad);
    printf("counting: min over chunks of sum_x sum_j a_j / (T I/32) = %.3f (chunk %ld); max #starts with total <= I/16 = %ld of T=%ld\n",
           min_ratio, min_ratio_chunk, max_low, T);
    if (S) {
        printf("R* collisions: first level with different read states:"); for (int j = 0; j < I; j++) if (state_first[j]) printf(" %d:%ld", j, state_first[j]);
        printf("  none:%ld  (at that level: distance not = 2 mod 4 or heights unequal: %ld)\n", state_none, state_mod4_bad);
        printf("R* collisions whose first state difference is at level v2(x'-x)-1: %ld\n", state_at_v1);
        printf("R* collisions: v2(x'-x) histogram:"); for (int j = 0; j < 64; j++) if (coll_v_hist[j]) printf(" %d:%ld", j, coll_v_hist[j]); printf("\n");
    }
    return 0;
}
