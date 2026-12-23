// Corollary 8.1: collisions of depth h in the tiles W_H(2; b).  g++ -O2 collisions.cpp ; ./collisions HMAX
// For every b in {0,1}^H the row W_{H-h}(2; b_1..b_{H-h}) is written out, and the phase t in {0,1}^h is carried
// along it from t = b_{H-h+1}..b_H by g_c(beta, t) = (1 - beta, g_{1+beta}^c t).  A collision is a pair of cuts
// before the same letter whose phases differ in the last bit only.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using std::vector; typedef unsigned U;
static vector<U> g[2];                                  // g[c-1][t], bit 0 of t is the first bit
static void tables(int h) {
  vector<U> A[2] = {vector<U>(1, 0), vector<U>(1, 0)};
  for (int m = 1; m <= h; m++) {
    vector<U> B[2] = {vector<U>(1u << m), vector<U>(1u << m)};
    for (U t = 0; t < (1u << m); t++) { U beta = t & 1, s = t >> 1; for (int c = 1; c <= 2; c++) { s = A[beta][s]; B[c - 1][t] = (1 - beta) | s << 1; } }
    A[0].swap(B[0]); A[1].swap(B[1]);
  }
  g[0].swap(A[0]); g[1].swap(A[1]);
}
static long long without(int h, int H) {                // number of b in {0,1}^H whose tile has no collision
  int m = H - h; long long bad = 0; U top = 1u << (h - 1);
  vector<int> seen(2u << h, -1); int stamp = 0;
  for (U b = 0; b < (1u << m); b++) {
    vector<char> w(1, 2), v;
    for (int j = 0; j < m; j++) { char c = char(1 + (b >> j & 1)); v.clear(); for (char x : w) { v.push_back(c); if (x == 2) v.push_back(c); c = char(3 - c); } w.swap(v); }
    for (U t0 = 0; t0 < (1u << h); t0++) {
      U t = t0; bool hit = false; stamp++;
      for (char c : w) { if (seen[(t ^ top) << 1 | U(c - 1)] == stamp) { hit = true; break; } seen[t << 1 | U(c - 1)] = stamp; t = g[c - 1][t]; }
      if (!hit) bad++;
    }
  }
  return bad;
}
int main(int argc, char** argv) {
  int hmax = atoi(argv[1]);
  for (int h = 1; h <= hmax; h++) {
    tables(h); long long last = -1, now; int H = h;
    while (true) { now = without(h, H); if (now == 0 && without(h, H + 1) == 0) break; last = now; H++; }
    printf("h = %d: every tile W_H(2; b) has a collision for H = %d and H = %d, hence for all H >= %d; at H = %d there are %lld tiles without one\n", h, H, H + 1, H, H - 1, last);
    fflush(stdout);
  }
}
