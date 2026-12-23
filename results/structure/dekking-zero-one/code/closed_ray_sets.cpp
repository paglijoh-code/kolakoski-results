// Lower bound for the size of a finite nonempty set of rays that is closed under
//   family U:  sigma and Upsilon (formula (10.1)),            this is Theorem 26(d);
//   family R:  sigma and R, R(c u) = g_c(u),                  this is Remark 11.2(d).
// Usage: closed_ray_sets FAMILY M [ORDER]   (ORDER 0: 1 before 2, ORDER 1: 2 before 1; any order gives a proof).
// Method. Let O be such a set and x a prefix of length n of a member. Put A_n = {x}; from A_k take all prefixes of length k-1,
// all images under sigma (length k-1) and under R (length k-1) or Upsilon (length k-2). These sets consist of prefixes of
// members of O, so |O| >= |A_k| for every k. Take x as a prefix of the least member of O: then no generated word is smaller
// than the prefix of x of its length. The search walks through all x, drops x when a smaller word is generated, and stops
// at x when some |A_k| >= M. If the search ends, every such O has at least M elements.
// A word of k letters is stored in k bits, first letter = bit 0, value 0 for the letter 1 and 1 for the letter 2.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
typedef uint64_t u;
static int M, order2, famR, maxd = 0;
static long nodes = 0;
static const int D = 18;                         // crossings of words of at most D letters are tabulated
static std::vector<uint32_t> tab[2][2];          // tab[inverse][c - 1]
static u direct(int c, u w, int d, int inv) {    // g_{c+1} or its inverse from g_c(i u) = (3 - i) g_i^c(u)
  if (!d) return 0;
  int f = w & 1, i = inv ? 1 - f : f; u s = w >> 1;
  for (int j = 0; j <= c; j++) s = direct(i, s, d - 1, inv);
  return (s << 1) | (u)(1 - f);
}
static u cross(int c, u w, int d, int inv) {
  if (d <= D) return d ? tab[inv][c][w & ((1u << d) - 1)] & ((1u << d) - 1) : 0;
  int f = w & 1, i = inv ? 1 - f : f; u s = w >> 1;
  for (int j = 0; j <= c; j++) s = cross(i, s, d - 1, inv);
  return (s << 1) | (u)(1 - f);
}
static bool smaller(u a, u b) { u x = a ^ b; return x && (int)((a >> __builtin_ctzll(x)) & 1) == order2; }
static int bound(u x, int n) {                   // -1: x is not a prefix of the least member
  std::vector<u> A{x}, B, C; size_t best = 1;    // A: words of length k, B: of length k-1 found so far, C: of length k-2
  for (int k = n; k > 0; k--) {
    u m = (1ull << (k - 1)) - 1; C.clear();
    for (u w : A) {
      B.push_back(w & m); B.push_back(w >> 1);
      if (famR) B.push_back(cross(w & 1, w >> 1, k - 1, 0));
      else if (k >= 2) { int r0 = w & 1, r1 = (w >> 1) & 1; C.push_back(r0 ? cross(r1, w >> 2, k - 2, 0) : cross(1 - r1, w >> 2, k - 2, 1)); }
    }
    std::sort(B.begin(), B.end()); B.erase(std::unique(B.begin(), B.end()), B.end());
    for (u w : B) if (smaller(w, x & m)) return -1;
    A.swap(B); B.swap(C); best = std::max(best, A.size());
    if ((int)best >= M) return best;
  }
  return best;
}
static void walk(u x, int n) {
  nodes++; maxd = std::max(maxd, n);
  if (n > 60) { puts("stopped at length 60: nothing proved"); exit(1); }
  int r = bound(x, n);
  if (r < 0 || r >= M) return;
  walk(x, n + 1); walk(x | (1ull << n), n + 1);
}
int main(int argc, char **argv) {
  if (argc < 3) return 2;
  famR = argv[1][0] == 'R'; M = atoi(argv[2]); order2 = argc > 3 ? atoi(argv[3]) : 0;
  if (M < 2) return 2;
  for (auto &t : tab) for (auto &v : t) v.assign(1u << D, 0);
  for (int d = 1; d <= D; d++) for (int inv = 0; inv < 2; inv++) {
    // level d from level d-1; the entries for d letters are read modulo 2^(d-1), so new vectors are filled first
    std::vector<uint32_t> a(tab[inv][0]), b(tab[inv][1]); uint32_t h = (1u << (d - 1)) - 1;
    for (uint32_t w = 0; w < (1u << d); w++) {
      int f = w & 1; const auto &t = tab[inv][inv ? 1 - f : f]; uint32_t p = t[w >> 1] & h, q = t[p] & h;
      a[w] = p << 1 | (1 - f); b[w] = q << 1 | (1 - f);
    }
    tab[inv][0].swap(a); tab[inv][1].swap(b);
  }
  for (u w = 0; w < 4096; w++) for (int c = 0; c < 2; c++)
    if (direct(c, w, 12, 0) != cross(c, w, 12, 0) || direct(c, w, 12, 1) != cross(c, w, 12, 1) || cross(c, cross(c, w, 12, 0), 12, 1) != w) { puts("table error"); return 1; }
  walk(0, 0);
  printf("closed under sigma and %s: at least %d elements (search finite: %ld words, longest %d)\n", famR ? "R" : "Upsilon", M, nodes, maxd);
}
