// The test of Theorem 39 for n <= NMAX (Remark 13.2). Exact, exhaustive.
// Stages: W_0 = 2, W_{j+1} = E_a(W_j) with a in {1,2} the letter of the first run. For each expansion the program computes the
// length s_j of the longest common word of W_j and W_{j+1} with a suffix automaton of W_j. A branch is followed as long as
// all s_j < NMAX. For every n <= NMAX this gives H(n), the largest height of an expansion with s_j < n for all its stages.
// Output: for each value H the least n with H(n) = H, and the number of expansions with all s_j < NMAX by height.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>
using std::vector;
typedef vector<uint8_t> W;
struct Automaton {
  vector<int> len, link; vector<std::array<int, 2>> nx; int last;
  explicit Automaton(const W &w) { len.reserve(2 * w.size() + 2); link.reserve(2 * w.size() + 2); nx.reserve(2 * w.size() + 2);
    node(0, -1, {-1, -1}); last = 0; for (int c : w) add(c - 1); }
  int node(int l, int k, std::array<int, 2> n) { len.push_back(l); link.push_back(k); nx.push_back(n); return (int)len.size() - 1; }
  void add(int c) {
    int cur = node(len[last] + 1, -1, {-1, -1}), p = last;
    while (p != -1 && nx[p][c] == -1) { nx[p][c] = cur; p = link[p]; }
    if (p == -1) link[cur] = 0;
    else {
      int q = nx[p][c];
      if (len[p] + 1 == len[q]) link[cur] = q;
      else {
        int cl = node(len[p] + 1, link[q], nx[q]);
        while (p != -1 && nx[p][c] == q) { nx[p][c] = cl; p = link[p]; }
        link[q] = link[cur] = cl;
      }
    }
    last = cur;
  }
  int longest_common(const W &t) const {
    int v = 0, l = 0, best = 0;
    for (int ch : t) { int c = ch - 1;
      while (v && nx[v][c] == -1) { v = link[v]; l = len[v]; }
      if (nx[v][c] != -1) { v = nx[v][c]; l++; }
      best = std::max(best, l); }
    return best;
  }
};
static W expand(const W &w, int a) { W r; r.reserve(2 * w.size()); for (int c : w) { r.insert(r.end(), c, (uint8_t)a); a = 3 - a; } return r; }
static int NMAX; static vector<int> top;                 // top[m]: largest height of an expansion with max s_j = m
static vector<long> count_;
static void go(const W &w, int h, int m) {
  if ((int)count_.size() <= h) count_.resize(h + 1, 0);
  count_[h]++; top[m] = std::max(top[m], h);
  Automaton A(w);
  for (int a = 1; a <= 2; a++) { W y = expand(w, a); int s = std::max(m, A.longest_common(y)); if (s < NMAX) go(y, h + 1, s); }
}
int main(int argc, char **argv) {
  NMAX = argc > 1 ? atoi(argv[1]) : 100; if (NMAX < 1) return 2;
  top.assign(NMAX, -1); go(W{2}, 0, 0);
  printf("least n with H(n) = H:"); int H = -1;
  for (int n = 1; n <= NMAX; n++) if (top[n - 1] > H) { H = top[n - 1]; printf(" %d:%d", H, n); }
  printf("\nH(%d) = %d\nexpansions of height 0, 1, ... in which no two adjacent stages share a word of length %d:\n", NMAX, H, NMAX);
  for (long c : count_) printf(" %ld", c);
  puts(""); return 0;
}
