// Second program for Remark 13.2, sharing no code with adjacent_rows.cpp and using no suffix automaton.
// For one n it walks through all expansions of a 2 in which no two adjacent stages share a word of length n.
// A rolling hash modulo 2^61 - 1 finds candidates; every reported common word is confirmed letter by letter, and "none" is exact,
// since equal words have equal hashes. A hash collision inside one stage stops the program.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
using u64 = uint64_t; using V = std::vector<unsigned char>;
static const u64 P = (1ULL << 61) - 1, Q = 911382323ULL * 1000003ULL % P;
static int n; static u64 top = 1; static long cnt[200];
static inline u64 mul(u64 a, u64 b) { __uint128_t t = (__uint128_t)a * b; u64 r = (u64)(t & P) + (u64)(t >> 61); return r >= P ? r - P : r; }
template <class F> static bool scan(const V &w, F f) {
  if ((int)w.size() < n) return false;
  u64 h = 0;
  for (size_t i = 0; i < w.size(); i++) {
    if ((int)i >= n) { h += P - mul(top, w[i - n]); if (h >= P) h -= P; }
    h = mul(h, Q) + w[i]; if (h >= P) h -= P;
    if ((int)i >= n - 1 && f(h, i + 1 - n)) return true;
  }
  return false;
}
static bool share(const V &a, const V &b) {
  if ((int)a.size() < n || (int)b.size() < n) return false;
  int lg = 4; while ((1u << lg) < 2 * a.size()) lg++;
  u64 mask = (1u << lg) - 1; static std::vector<uint32_t> id; static std::vector<u64> key;
  id.assign(mask + 1, 0); if (key.size() < mask + 1) key.resize(mask + 1);
  auto slot = [&](u64 h) { return (h * 0x9E3779B97F4A7C15ULL) >> (64 - lg); };
  bool bad = false;
  scan(a, [&](u64 h, size_t i) { u64 s = slot(h);
    while (id[s]) { if (key[s] == h) { if (memcmp(&a[id[s] - 1], &a[i], n)) bad = true; return false; } s = (s + 1) & mask; }
    id[s] = i + 1; key[s] = h; return false; });
  if (bad) { puts("hash collision inside one stage"); exit(3); }
  return scan(b, [&](u64 h, size_t i) { u64 s = slot(h);
    while (id[s]) { if (key[s] == h) { if (!memcmp(&a[id[s] - 1], &b[i], n)) return true; puts("false hash match"); return false; } s = (s + 1) & mask; }
    return false; });
}
static void go(const V &w, int h) {
  cnt[h]++;
  for (int a = 1; a <= 2; a++) { V y; y.reserve(2 * w.size()); int c = a;
    for (int r : w) { y.push_back(c); if (r == 2) y.push_back(c); c = 3 - c; }
    if (!share(w, y)) go(y, h + 1); }
}
int main(int c, char **v) {
  n = c > 1 ? atoi(v[1]) : 100; for (int i = 1; i <= n; i++) top = i == 1 ? 1 : mul(top, Q);
  go(V{2}, 0); int h = 0; while (cnt[h]) h++;
  printf("H(%d) = %d\nexpansions of height 0, 1, ... in which no two adjacent stages share a word of length %d:\n", n, h - 1, n);
  for (int i = 0; i < h; i++) printf(" %ld", cnt[i]);
  puts(""); return 0;
}
