// Samples of the word average E_h(n) for larger heights h. The numbers have statistical errors.
// usage: sample a b h tiles per-tile n budget seed      letters a < b
//
// Sampling. Take a random tile of height h with root b, each of the 2^h types with equal probability, and
// in it a place (i, j) that crosses a cut between two children of the root, with probability
// proportional to 1/|V|, V = w[i..j). Keep it if w[i] = w[j] and the closed word Va is born at height h.
// The weight is (sum of 1/|V| over all crossing places of the tile) / (number of places of Va in all
// tiles of height h). So every word V of B_h counts with the weight 1/|V|, up to one common factor.
// The birth height and the number of places are found by undoing the expansions, with all possible
// lengths of the first and the last run.
// Shares. V fixes a column to depth n if the lengths l_0, ..., l_{n-1} are even. All columns are followed
// as a tree; if a level has more letters than the budget, the branches are kept at random with the
// inverse weight, which does not change the mean.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
typedef vector<unsigned char> Word;
static int A, B, N;
static mt19937_64 rng;
static double uniform() { return (rng() >> 11) * (1.0 / 9007199254740992.0); }

static Word expand(const Word& w, int c) {
  Word o;
  for (int k : w) { o.insert(o.end(), k, (unsigned char)c); c = A + B - c; }
  return o;
}
struct Sums { long long even, odd; };          // sums of the letters at the places 0, 2, ... and 1, 3, ...
static Sums sums(const Word& w) {
  Sums s = {0, 0};
  for (size_t i = 0; i < w.size(); i++) (i % 2 ? s.odd : s.even) += w[i];
  return s;
}
// f[n] = share of the columns that V fixes to depth n, under the length law of its first letter
struct Branch { Word v, a; double weight; };
static vector<double> shares(const Word& V, double budget) {
  vector<double> f(N + 1, 0.0);
  f[0] = 1;
  if (V.size() % 2) return f;
  f[1] = 1;
  Sums s = sums(V);
  if ((s.even + s.odd) % 2 || N < 2) return f;
  f[2] = 1;
  int a = V[0];
  vector<Branch> level(1, Branch{V, Word(1, (unsigned char)a), 1.0});
  double norm = a;
  for (int n = 3; n <= N; n++) {               // choose the first letter c of the next row
    struct Child { int parent, c; };
    vector<Child> next;
    double mass = 0, letters = 0;
    norm *= A + B;
    for (size_t k = 0; k < level.size(); k++) {
      Sums v = sums(level[k].v), u = sums(level[k].a);
      for (int c : {A, B}) {
        int d = A + B - c;
        if ((c * v.even + d * v.odd) % 2) continue;     // length two rows lower, if the next row begins with c
        mass += level[k].weight * (c * u.even + d * u.odd);
        letters += v.even + v.odd;
        next.push_back(Child{(int)k, c});
      }
    }
    f[n] = mass / norm;
    if (next.empty() || n == N) break;
    double p = min(1.0, budget / letters);
    vector<Branch> below;
    for (auto& x : next) {
      if (p < 1 && uniform() >= p) continue;
      below.push_back(Branch{expand(level[x.parent].v, x.c), expand(level[x.parent].a, x.c), level[x.parent].weight / p});
    }
    level.swap(below);
    if (level.empty()) break;
  }
  return f;
}
// birth height of w, and the number of its places in the tiles of that height with root b
static pair<int, double> birth(const Word& w0) {
  vector<pair<Word, double>> now(1, {w0, 1.0});
  for (int h = 0; h < 200 && !now.empty(); h++) {
    double small = 0, large = 0;
    for (auto& x : now) if (x.first.size() == 1) (x.first[0] == A ? small : large) += x.second;
    if (small + large > 0) return {h, large};
    vector<pair<Word, double>> up;
    auto add = [&](const Word& y, double m) {
      for (auto& z : up) if (z.first == y) { z.second += m; return; }
      up.push_back({y, m});
    };
    for (auto& x : now) {
      const Word& w = x.first;
      Word r;
      bool ok = true;
      for (size_t i = 0; i < w.size() && ok;) {
        size_t j = i;
        while (j < w.size() && w[j] == w[i]) j++;
        ok = j - i <= (size_t)B;
        r.push_back((unsigned char)(j - i));
        i = j;
      }
      size_t m = r.size();
      for (size_t k = 1; k + 1 < m && ok; k++) ok = r[k] == A || r[k] == B;
      if (!ok) continue;
      if (m == 1) {
        for (int F : {A, B}) if (F >= r[0]) add(Word(1, (unsigned char)F), x.second * (F - r[0] + 1));
        continue;
      }
      for (int F : {A, B}) for (int G : {A, B}) if (F >= r[0] && G >= r[m - 1]) {
        Word y = r; y[0] = F; y[m - 1] = G; add(y, x.second);
      }
    }
    now.swap(up);
  }
  return {-1, 0.0};
}

int main(int argc, char** argv) {
  if (argc != 9) return 1;
  A = atoi(argv[1]); B = atoi(argv[2]);
  int h = atoi(argv[3]); long tiles = atol(argv[4]); int per = atoi(argv[5]);
  N = atoi(argv[6]); double budget = atof(argv[7]); rng.seed(atoll(argv[8]));
  const int batches = 20;
  vector<double> Z(batches, 0.0), sum(N + 1, 0.0), square(N + 1, 0.0);
  vector<vector<double>> S(batches, vector<double>(N + 1, 0.0));
  double z = 0, length = 0;
  for (long t = 0; t < tiles; t++) {
    int b = t * batches / tiles;
    Word w(1, (unsigned char)B);
    vector<long> cut;                          // cut[k] = start of the child number k of the root
    for (int i = 0; i < h; i++) {
      if (i == 0) for (int k = 0; k <= B; k++) cut.push_back(k);
      else {
        vector<long> at(1, 0);
        for (int x : w) at.push_back(at.back() + x);
        for (long& c : cut) c = at[c];
      }
      w = expand(w, rng() >> 40 & 1 ? A : B);
    }
    long L = w.size();
    vector<double> cum(L, 0.0);                // crossing places of length at most r, weighted by 1/r
    for (long r = 1; r < L; r++) {
      double c = L - r;
      for (int k = 0; k < B; k++) c -= max(0L, cut[k + 1] - cut[k] - r);
      cum[r] = cum[r - 1] + c / r;
    }
    for (int k = 0; k < per; k++) {
      long r = lower_bound(cum.begin(), cum.end(), uniform() * cum[L - 1]) - cum.begin(), i, j;
      r = max(1L, min(r, L - 1));
      for (;;) {                               // a uniform crossing place of length r
        long c = cut[1 + rng() % (B - 1)];
        i = c - r + (long)(uniform() * r); j = i + r;
        if (i < 0 || j >= L) continue;
        int crossed = 0;
        for (int m = 1; m < B; m++) crossed += cut[m] > i && cut[m] <= j;
        if (uniform() * crossed < 1) break;
      }
      if (w[i] != w[j]) continue;
      auto born = birth(Word(w.begin() + i, w.begin() + j + 1));
      if (born.first != h) continue;
      double weight = cum[L - 1] / born.second;
      vector<double> f = shares(Word(w.begin() + i, w.begin() + j), budget);
      Z[b] += weight; z += weight; length += weight * r;
      for (int n = 0; n <= N; n++) { double x = weight * f[n]; S[b][n] += x; sum[n] += x; square[n] += x * x; }
    }
  }
  printf("letters %d,%d  h=%d  Z_h/s^h %.4f (mean of the two letters)  mean length %.0f\n", A, B, h,
         z / 2 / (pow((A + B) / 2.0, h) * tiles * per), length / z);
  for (int n = 2; n <= N; n += 2) {
    double m = sum[n] / z, e = 0, eff = square[n] > 0 ? sum[n] * sum[n] / square[n] : 0;
    for (int b = 0; b < batches; b++) { double d = S[b][n] - m * Z[b]; e += d * d; }
    if (eff < 20) { printf("  n=%-2d fewer than 20 effective samples\n", n); break; }
    printf("  n=%-2d E_h(n) %.2e   2^n E_h(n) %.3f (error %.3f)   effective samples %.0f\n", n, m, ldexp(m, n), ldexp(sqrt(e) / z, n), eff);
  }
}
