// Window means and collision sums for prefixes of K = 1221121221...  Exact integers; decimals are printed from them.
//   numbers windows N KMAX     for k = 2..KMAX: mean over 0 <= x < N of |bias(K_{x+1}..K_{x+2^k}) - bias(K_1..K_N)|, and k times it
//   numbers collisions N TMAX  for t = 1..TMAX: C_t = sum over types u with t digits of (number of cuts x < N of type u)^2,
//                              and 2^(t+1) C_t / N^2.  Type of x: next letter and the parities of x, P(x), P(P(x)), ... (t of them).
// bias = (#2 - #1)/length.  Memory: N/8 bytes for K, and for collisions 24*2^TMAX bytes.  N < 2^32.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
typedef uint64_t u64; typedef int64_t i64; typedef __int128 i128;

static std::vector<u64> two;                       // bit x is 1 if K_{x+1} = 2
static inline unsigned is2(u64 x) { return (two[x >> 6] >> (x & 63)) & 1; }
static void makeK(u64 n) {
    two.assign(n / 64 + 2, 0);
    two[0] = 6;                                    // 1 2 2
    u64 len = 3; unsigned letter = 0;              // next run consists of 1s
    for (u64 run = 2; len < n; run++, letter ^= 1)
        for (unsigned j = 0; j <= is2(run); j++, len++)
            if (letter) two[len >> 6] |= u64(1) << (len & 63);
}

static void windows(u64 N, int kmax) {
    makeK(N + (u64(1) << kmax));
    u64 twos = 0;
    for (u64 x = 0; x < N; x++) twos += is2(x);
    printf("windows N=%llu, letters 2: %llu\n", (unsigned long long)N, (unsigned long long)twos);
    double total = 0;
    for (int k = 2; k <= kmax; k++) {
        const u64 h = u64(1) << k;
        std::vector<u64> often(h + 1, 0);          // how many windows contain c letters 2
        u64 c = 0;
        for (u64 x = 0; x < h; x++) c += is2(x);
        for (u64 x = 0; x < N; x++) { often[c]++; c += is2(x + h); c -= is2(x); }
        i128 sum = 0;                              // |2c/h - 2 twos/N| = 2|cN - h twos|/(hN)
        for (u64 j = 0; j <= h; j++) if (often[j]) {
            i128 d = (i128)j * N - (i128)h * twos;
            sum += (d < 0 ? -d : d) * often[j];
        }
        double mean = (double)(2 * (long double)sum / h / N / N);
        total += mean;
        printf("k=%d mean=%.10g k*mean=%.10g\n", k, mean, k * mean);
    }
    printf("sum over k=2..%d: %.8g\n", kmax, total);
}

// A column with d digits is a number whose HIGHEST bit is the parity of x, so dropping the last digit is a shift.
// step[2v+a]: column after the letter 1+a.  The first digit f flips.  The other digits cross 1+a letters of the run, 1+f each.
static std::vector<uint32_t> steps(int d) {
    std::vector<uint32_t> s(2, 0);
    for (int e = 1; e <= d; e++) {
        const uint32_t half = uint32_t(1) << (e - 1);
        std::vector<uint32_t> n(4 * (size_t)half);
        for (uint32_t f = 0; f < 2; f++) for (uint32_t tail = 0; tail < half; tail++) {
            uint32_t once = s[2 * tail + f], twice = s[2 * once + f], v = f * half + tail, g = (1 - f) * half;
            n[2 * v] = g + once; n[2 * v + 1] = g + twice;
        }
        s.swap(n);
    }
    return s;
}
static void direct(int d) {                        // compare with the definition, by iterating P
    const u64 M = 300; u64 len = M;
    for (int i = 0; i < d; i++) len = len * 8 / 5 + 8;
    makeK(len);
    std::vector<u64> P(1, 0);
    for (u64 x = 0; x < len; x++) P.push_back(P.back() + 1 + is2(x));
    std::vector<uint32_t> s = steps(d);
    uint32_t v = 0;
    for (u64 x = 0; x < M; x++) {
        u64 y = x; uint32_t w = 0;
        for (int i = 0; i < d; i++) { w = 2 * w + (y & 1); if (i + 1 < d) y = P.at(y); }
        if (w != v) { printf("FAIL at x=%llu\n", (unsigned long long)x); exit(1); }
        v = s[2 * v + is2(x)];
    }
    printf("columns with %d digits agree with the definition for x < %llu\n", d, (unsigned long long)M);
}
static void collisions(u64 N, int tmax) {
    direct(12);
    makeK(N);
    std::vector<u64> often(size_t(2) << tmax, 0);  // often[2v+a]
    { std::vector<uint32_t> s = steps(tmax);
      uint32_t v = 0;
      for (u64 x = 0; x < N; x++) { uint32_t i = 2 * v + is2(x); often[i]++; v = s[i]; } }
    std::vector<i128> C(tmax + 1);
    for (int t = tmax; t >= 1; t--) {
        const size_t size = size_t(1) << t;
        for (size_t i = 0; i < 2 * size; i++) C[t] += (i128)often[i] * often[i];
        for (size_t v = 0; v < size / 2; v++) for (int a = 0; a < 2; a++) often[2 * v + a] = often[4 * v + a] + often[4 * v + 2 + a];
    }
    printf("collisions N=%llu\n", (unsigned long long)N);
    for (int t = 1; t <= tmax; t++)
        printf("t=%d C=%llu 2^(t+1)*C/N^2=%.10f\n", t, (unsigned long long)C[t], (double)((long double)C[t] / N / N * (u64(2) << t)));
}
int main(int argc, char** argv) {
    if (argc != 4) { fprintf(stderr, "usage: numbers windows|collisions N MAX\n"); return 2; }
    u64 N = strtoull(argv[2], 0, 10); int top = atoi(argv[3]);
    if (N < 16 || N >= (u64(1) << 32) || top < 2 || top > 26) return 2;
    if (!strcmp(argv[1], "windows")) windows(N, top);
    else if (!strcmp(argv[1], "collisions")) collisions(N, top);
    else return 2;
}
