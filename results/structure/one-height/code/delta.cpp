// Exact delta_m = max |#2-#1|/length over all m-fold expansions of a letter 2 (all 2^m strings of first letters).
// Usage: delta M. Recursion: (2.1) and (2.2) of structure/local-comparison; quotients are compared in integers. e_{m-1} is rounded (floating point).
// Strings are coded with the first letter in bit 0 (bit 0 = letter 1, bit 1 = letter 2).
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
typedef uint32_t U; typedef int32_t I; typedef int64_t LL;
int main(int argc, char** argv) {
  int M = argc > 1 ? atoi(argv[1]) : 18;
  if (M < 1 || M > 26) return 2;
  // height n = m-1: crossing maps g1, g2; length and discrepancy of the expansions of 2 (L, D) and of 1 (S, d)
  vector<U> g1{0}, g2{0}; vector<I> L{1}, S{1}, D{1}, d{-1};
  printf(" m      delta_m             rounded   e_(m-1)  shortest  longest\n");
  for (int m = 1; m <= M; m++) {
    size_t N = size_t(1) << (m - 1); U full = U(N - 1);
    auto len = [&](U u, int two) -> I { return two ? L[u] + L[g2[u]] : S[u] + S[g1[u]]; };
    auto dis = [&](U u, int two) -> I { return two ? D[u] + D[g2[u]] : d[u] + d[g1[u]]; };
    LL p = 0, q = 1; I lo = INT32_MAX, hi = 0; double e = 0;
    for (U u = 0; u < N; u++) for (int two = 0; two < 2; two++) {
      I l = len(u, two), a = dis(u, two);
      if (LL(abs(a)) * q > p * l) { p = abs(a); q = l; }
      lo = min(lo, l); hi = max(hi, l);
      if (!two) { U c = u ^ full; e = max(e, fabs(double(a) / l - double(dis(c, 1)) / len(c, 1))); }
    }
    LL g = gcd(p, q); char f[40]; snprintf(f, sizeof f, "%lld/%lld", (long long)(p / g), (long long)(q / g));
    printf("%2d  %14s  %.7f = %.3e  %.4f  %8d %8d\n", m, f, double(p) / q, double(p) / q, e, lo, hi); fflush(stdout);
    if (m == M) break;
    vector<U> a(2 * N), b(2 * N); vector<I> L2(2 * N), S2(2 * N), D2(2 * N), d2(2 * N);
    for (U u = 0; u < N; u++) {
      a[2 * u] = 2 * g1[u] + 1; b[2 * u] = 2 * g1[g1[u]] + 1;      // g_c(1u) = 2 g_1^c(u)
      a[2 * u + 1] = 2 * g2[u]; b[2 * u + 1] = 2 * g2[g2[u]];      // g_c(2u) = 1 g_2^c(u)
      for (int two = 0; two < 2; two++) { L2[2 * u + two] = len(u, two); D2[2 * u + two] = dis(u, two); }
      S2[2 * u] = S[u]; d2[2 * u] = d[u]; S2[2 * u + 1] = L[u]; d2[2 * u + 1] = D[u];
    }
    g1.swap(a); g2.swap(b); L.swap(L2); S.swap(S2); D.swap(D2); d.swap(d2);
  }
}
