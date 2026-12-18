/* avg.c -- numerical test of Lemma 7 (transfer from aligned starts to all positions) on K.
 *
 * Parameters m, I, M; T = 2^I, L = 3m, R = 4T^2 (or given).  Retained starts: the chunks [kT, kT+T),
 * k = 0 .. floor(M/T)-2.  For each retained x and j < I:
 *   Y_j(x) = [P^j(x+m), P^j(x+2m)),   G(y) = H_R(y) - H_m(y),   H_b(y) = max{ d(t) : |t-y| <= b, t >= 0 }.
 * Checked exactly (no hypothesis on d needed):
 *   (a) pointwise: G(y) >= a_j(x) for every y in Y_j(x);
 *   (b) multiplicity: every y lies in at most m of the Y_j(x) (fixed j); max multiplicity reported;
 *   (c) Y_j(x) subset [0, P^j(M));
 *   (d) sum_x |Y_j(x)| a_j(x) <= m * sum_{y < P^j(M)} G(y)   [consequence of (a)-(c)].
 * Reported (these use the bounded-range estimates of the proof, which real K does not satisfy at these sizes):
 *   min_x |Y_j(x)| / (r^j m)   (proof: >= 1/2 when m >= 2B),   P^j(M) / (r^j M)   (proof: <= 2 when M >= B),
 *   sum_x a_j(x)  versus  4 M Delta_j,  Delta_j = F_R(P^j M) - F_m(P^j M),  and sum_j Delta_j versus I/256.
 * usage: avg N m I M [R]   (rule K)
 */
#include "seq.h"
#include <math.h>

static void sliding_max(const int32_t *d, long n, long Y, long b, int32_t *out) {
    /* out[y] = max d[t] over t in [max(0,y-b), min(n,y+b)], y < Y */
    long *dq = xmalloc(sizeof(long) * (size_t)(2 * b + 4)); long cap = 2 * b + 4;
    long head = 0, tail = 0;   /* circular deque of indices, values decreasing */
    long next = 0;
    for (long y = 0; y < Y; y++) {
        long hi = y + b; if (hi > n) hi = n;
        while (next <= hi) {
            while (tail > head && d[dq[(tail - 1) % cap]] <= d[next]) tail--;
            dq[tail % cap] = next; tail++; next++;
        }
        while (dq[head % cap] < y - b) head++;
        out[y] = d[dq[head % cap]];
    }
    free(dq);
}

int main(int argc, char **argv) {
    if (argc < 5) die("usage: avg N m I M [R]");
    long N = atol(argv[1]); int m = atoi(argv[2]); int I = atoi(argv[3]); long M = atol(argv[4]);
    long T = 1L << I; int L = 3 * m; long R = argc > 5 ? atol(argv[5]) : 4 * T * T;
    if (M < 4 * T) die("need M >= 4T");
    if (3 * m > T) die("need 3m <= T");
    rule_t K = rule_K();
    uint8_t *x = xmalloc(N + 16);
    gen(&K, N, x, NULL);
    int32_t *d = heights(x, N);
    long checked; if (verify_P(&K, x, d, N, 1, &checked)) die("P identity");
    free(x);
    rmq_t Q; rmq_build(&Q, d, N);
    long PM[64]; PM[0] = M; for (int j = 1; j < I; j++) PM[j] = Pmap(d, 1, PM[j - 1]);
    long Y = PM[I - 1];
    if (Y + R > N) die("N too small for P^{I-1}(M) + R");
    int32_t mn = 0, mx = 0; for (long t = 0; t <= Y + R; t++) { if (d[t] < mn) mn = d[t]; if (d[t] > mx) mx = d[t]; }
    printf("# avg: rule=K N=%ld m=%d L=%d I=%d T=%ld R=%ld M=%ld  P^{I-1}(M)=%ld  range of d on [0,P^{I-1}(M)+R]: [%d,%d], B=%d\n",
           N, m, L, I, T, R, M, Y, mn, mx, mx - mn);
    long nch = M / T - 1, X = nch * T;
    int32_t *A = xmalloc(sizeof(int32_t) * (size_t)X * I);
    long W1 = T + L + 1; long *cur = xmalloc(sizeof(long) * W1);
    double minchunk = 1e300; long maxlow = 0;
    for (long ch = 0; ch < nch; ch++) {
        long c = ch * T;
        for (long t = 0; t < W1; t++) cur[t] = c + t;
        for (int j = 0; j < I; j++) {
            if (cur[W1 - 1] > M && j == 0) die("chunk window beyond M");
            int32_t Mj = rmq(&Q, cur[0], cur[W1 - 1]);
            for (long t = 0; t < T; t++) A[(c + t) * I + j] = Mj - rmq(&Q, cur[t], cur[t + L]);
            for (long t = 0; t < W1; t++) cur[t] = Pmap(d, 1, cur[t]);
        }
        double s = 0; long low = 0;
        for (long t = 0; t < T; t++) { long tt = 0; for (int j = 0; j < I; j++) tt += A[(c + t) * I + j]; s += tt; if (16 * tt <= I) low++; }
        s /= (double)T * I / 32.0; if (s < minchunk) minchunk = s; if (low > maxlow) maxlow = low;
    }
    printf("chunks=%ld retained starts=%ld (>= M/2: %s); per-chunk (2): min sum a/(T I/32) = %.2f, max #low-total starts = %ld of %ld\n",
           nch, X, 2 * X >= M ? "yes" : "NO", minchunk, maxlow, T);
    /* G = H_R - H_m on [0, Y) */
    int32_t *G = xmalloc(sizeof(int32_t) * (size_t)Y);
    int32_t *Hm = xmalloc(sizeof(int32_t) * (size_t)Y);
    sliding_max(d, N, Y, m, Hm);
    sliding_max(d, N, Y, R, G);
    for (long y = 0; y < Y; y++) { G[y] -= Hm[y]; if (G[y] < 0) die("H_R < H_m"); }
    free(Hm);
    int32_t *diff = xmalloc(sizeof(int32_t) * (size_t)(Y + 2));
    double r = 1.5, sumDelta = 0; long totpt = 0, totviol = 0;
    printf("  j     P^j(M)  P^j(M)/(r^jM)  min|Y|/(r^j m)  maxmult  sum_x a_j  4M*Delta_j   ratio   Delta_j    sum|Y|a <= m*sumG ?\n");
    for (int j = 0; j < I; j++) {
        long PjM = PM[j];
        double SH = 0; for (long y = 0; y < PjM; y++) SH += G[y];
        memset(diff, 0, sizeof(int32_t) * (size_t)(PjM + 2));
        double sumA = 0, sumYa = 0, minY = 1e300; long viol = 0, outside = 0;
        for (long xx = 0; xx < X; xx++) {
            long lo = xx + m, hi = xx + 2 * m;
            for (int k = 0; k < j; k++) { lo = Pmap(d, 1, lo); hi = Pmap(d, 1, hi); }
            int32_t a = A[xx * I + j];
            if (lo < 0 || hi > PjM) { outside++; continue; }
            for (long y = lo; y < hi; y++) if (G[y] < a) viol++;
            totpt += hi - lo;
            sumA += a; sumYa += (double)(hi - lo) * a;
            double yr = (hi - lo) / (pow(r, j) * m); if (yr < minY) minY = yr;
            diff[lo]++; diff[hi]--;
        }
        long run = 0, maxmult = 0; for (long y = 0; y <= PjM; y++) { run += diff[y]; if (run > maxmult) maxmult = run; }
        double Delta = SH / PjM; sumDelta += Delta; totviol += viol;
        printf("%3d %10ld  %8.4f      %8.4f       %4ld   %10.0f  %11.0f  %6.3f  %8.4f    %s (%.3g <= %.3g)%s%s\n",
               j, PjM, PjM / (pow(r, j) * M), minY, maxmult, sumA, 4.0 * M * Delta, sumA / (4.0 * M * Delta), Delta,
               sumYa <= m * SH ? "yes" : "NO", sumYa, m * SH, viol ? "  POINTWISE VIOLATIONS" : "", outside ? "  OUTSIDE" : "");
    }
    printf("pointwise checks G(y) >= a_j(x): %ld, violations %ld\n", totpt, totviol);
    printf("sum_j Delta_j = %.4f  vs  I/256 = %.4f\n", sumDelta, I / 256.0);
    return 0;
}
