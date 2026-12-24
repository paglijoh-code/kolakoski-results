// Words born at height h, each counted once with the weight 1/|V|.
// usage: birth a b H n     letters a < b, heights h = 1..H, column depth n (even, at most 12)
//
// V runs over the nonempty words with first letter c for which the closed word Vc lies in a tile of
// height h and in no lower one. E_h(k) is the mean of the share of columns that V fixes to depth k,
// under the length law of the root letter c, with the weights 1/|V|. The shares are integers over
// c*(a+b)^n; only the last division is done in floating point.
// Asserted for every tile and word:
//   - the tiles of height h have total length 2*(a+b)^h;
//   - at most r*(number of cuts) placements of length r cross a cut between two children of the root;
//   - letters 1,2: in each tile the crossing placements with 2^k | letter sum have weight <= 4L/2^k;
//   - letters 1,2: a word whose letter sum has exponent of two k misses a share >= 3^-k at depth 2k+2;
//   - letters 1,3: a word fixes all columns to depth n if its length is even, and none if it is odd.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <unordered_set>
#include <algorithm>
typedef unsigned long long u64;
using namespace std;
static int A, B, N;
#define CHECK(x) do { if (!(x)) { printf("FAILED: %s (line %d)\n", #x, __LINE__); exit(1); } } while (0)

static string expand(const string& w, int c) {
  string o;
  for (char x : w) { o.append(x - '0', char('0' + c)); c = A + B - c; }
  return o;
}
static int sum(const string& w) { int s = 0; for (char x : w) s += x - '0'; return s; }
// crossing one letter c, on strings of k digits; first digit = highest bit, bit 0 = letter A
static vector<int> crossing(int c, int k) {
  vector<int> r(1u << k, 0);
  if (!k) return r;
  int m = 1 << (k - 1);
  for (int bit = 0; bit < 2; bit++) {
    vector<int> p = crossing(bit ? B : A, k - 1);
    for (int u = 0; u < m; u++) {
      int v = u;
      for (int i = 0; i < c; i++) v = p[v];
      r[bit * m + u] = (1 - bit) * m + v;
    }
  }
  return r;
}

int main(int argc, char** argv) {
  CHECK(argc == 5);
  A = atoi(argv[1]); B = atoi(argv[2]); int H = atoi(argv[3]); N = atoi(argv[4]);
  int s = A + B, S = 1 << N;
  bool two = A == 1 && B == 2, three = A == 1 && B == 3;
  vector<int> cross[2] = {crossing(A, N), crossing(B, N)};
  vector<u64> mass[2]; u64 total[2];
  for (int e = 0; e < 2; e++) {               // length law: expanded length of the root over c*s^n
    int c = e ? B : A;
    u64 t = 0, want = c;
    for (int z = 0; z < S; z++) {
      string w(1, char('0' + c));
      for (int i = 0; i < N; i++) w = expand(w, (z >> (N - 1 - i)) & 1 ? B : A);
      mass[e].push_back(sum(w)); t += sum(w);
    }
    for (int i = 0; i < N; i++) want *= s;
    CHECK(t == want); total[e] = t;
  }
  printf("letters %d,%d; columns to depth %d under the length law\n", A, B, N);
  printf("entries: 2^k * E_h(k)\n%3s %6s %9s %9s", "h", "letter", "words", "Z_h/s^h");
  for (int k = 0; k <= N; k += 2) printf("   k=%-4d", k);
  printf("\n");
  vector<string> tiles = {string(1, char('0' + A)), string(1, char('0' + B))};
  unordered_set<string> born;
  double maxval = 0; u64 sh = 1;
  for (int h = 1; h <= H; h++) {
    sh *= s;
    vector<string> parents = tiles, next;
    for (auto& t : tiles) for (int c : {A, B}) next.push_back(expand(t, c));
    tiles.swap(next);
    u64 len = 0; for (auto& t : tiles) len += t.size();
    CHECK(len == 2 * sh);
    vector<string> fresh;
    unordered_set<string> now;
    vector<vector<vector<u64>>> W(2);         // W[e][r][k]: sum of the shares over new words of length r
    u64 count[2] = {0, 0};
    for (auto& t : tiles) {
      int L = t.size();
      // children of the root: the runs of the second row, expanded; read off from the type
      // (the tile is an expansion of a word of equal letters, so we rebuild it from the root)
      static vector<int> cuts; cuts.clear();
      size_t id = &t - &tiles[0];
      { // digits of the type, first letter first
        vector<int> dig; size_t x = id;
        for (int i = 0; i < h; i++) { dig.push_back(x & 1 ? B : A); x >>= 1; }
        reverse(dig.begin(), dig.end());
        int root = x ? B : A;
        string w(1, char('0' + root));
        w = expand(w, dig[0]);
        vector<int> at; for (int i = 1; i < (int)w.size(); i++) at.push_back(i);
        for (int i = 1; i < h; i++) {
          vector<int> sums(1, 0);
          for (char ch : w) sums.push_back(sums.back() + (ch - '0'));
          for (int& p : at) p = sums[p];
          w = expand(w, dig[i]);
        }
        CHECK(w == t); cuts = at;
      }
      if (cuts.empty()) continue;
      vector<int> chi(L + 1, 0), child(L, 0);
      for (int i = 0; i < L; i++) { chi[i + 1] = chi[i] + (t[i] - '0'); for (int c : cuts) child[i] += i >= c; }
      vector<vector<int>> P(L);               // column at place i as a function of the column at place 0
      P[0].resize(S); for (int z = 0; z < S; z++) P[0][z] = z;
      for (int i = 1; i < L; i++) { P[i].resize(S); auto& g = cross[t[i - 1] - '0' == B]; for (int z = 0; z < S; z++) P[i][z] = g[P[i - 1][z]]; }
      vector<int> placed(L, 0); vector<double> val(12, 0.0);
      for (int i = 0; i < L; i++) for (int j = i + 1; j < L; j++) {
        if (child[i] == child[j]) continue;
        int r = j - i; placed[r]++;
        int x = chi[j] - chi[i];
        for (int k = 1; k < 12 && x % (1 << k) == 0; k++) val[k] += 1.0 / r;
        if (t[i] != t[j]) continue;
        string key = t.substr(i, r + 1);
        if (born.count(key) || !now.insert(key).second) continue;
        int e = t[i] - '0' == B; count[e]++;
        vector<u64> m(N + 1, 0);              // m[k]: mass of columns that agree to depth k exactly, then to >= k
        for (int z = 0; z < S; z++) {
          int d = P[i][z] ^ P[j][z];
          m[d ? N - 32 + __builtin_clz(d) : N] += mass[e][P[i][z]];
        }
        for (int k = N - 1; k >= 0; k--) m[k] += m[k + 1];
        CHECK(m[0] == total[e]);
        if (two) {
          int k = x ? __builtin_ctz(x) : 0; u64 p3 = 1;
          for (int l = 0; l < k; l++) p3 *= 3;
          if (2 * k + 2 <= N) CHECK(p3 * (total[e] - m[2 * k + 2]) >= total[e]);
        }
        if (three) CHECK(m[N] == (r % 2 ? 0 : total[e]));
        if ((int)W[e].size() <= r) W[e].resize(r + 1, vector<u64>(N + 1, 0));
        for (int k = 0; k <= N; k++) W[e][r][k] += m[k];
      }
      for (int r = 1; r < L; r++) CHECK(placed[r] <= r * (int)cuts.size());
      if (two) for (int k = 1; k < 12; k++) { double q = val[k] * (1 << k) / L; CHECK(q <= 4); maxval = max(maxval, q); }
    }
    for (auto& w : now) born.insert(w);
    for (int e = 0; e < 2; e++) {
      if (!count[e]) { printf("%3d %6d %9d\n", h, e ? B : A, 0); continue; }
      vector<double> X(N + 1, 0.0);
      for (size_t r = 1; r < W[e].size(); r++) for (int k = 0; k <= N; k++) X[k] += double(W[e][r][k]) / r;
      printf("%3d %6d %9llu %9.5f", h, e ? B : A, count[e], X[0] / total[e] / sh);
      for (int k = 0; k <= N; k += 2) printf(" %8.4f", X[k] / X[0] * (1 << k));
      printf("\n");
    }
    fflush(stdout);
  }
  if (two) printf("largest weight * 2^k / L over all tiles and k: %.4f (bound 4)\n", maxval);
  printf("all assertions hold\n");
}
