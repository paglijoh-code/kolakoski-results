// The averages S_h(n) of Theorem 2, summed over all tiles of height h (floating point, no sampling).
// usage: seam a b H n      letters a < b, heights h = 1..H, depth n
//
// S_h(n) = 1/(2*s^h) * sum over tile types, sum over pairs of places i < j below different children of the
// root with equal letters, of f_n(V)/|V|, V = w[i..j), s = a+b. f_n(V) is the share of the columns that V fixes
// to depth n, for fair columns and for the length law of the letter w[i].
// Printed: 2*2^n*S_h(n)/g(h) with g(h) = mean of ln L_h - ln L_{h-1}, which tends to gamma. If every n-type had
// the same frequency in the row, the limit would be 1.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> Word;
static int A, B, N;
static Word expand(const Word& w, int c) {
  Word o;
  for (int k : w) { o.insert(o.end(), k, c); c = A + B - c; }
  return o;
}
static vector<int> crossing(int c, int k) {    // first digit = highest bit; bit 0 = letter a, 1 = letter b
  vector<int> r(1u << k, 0);
  if (!k) return r;
  int m = 1 << (k - 1);
  for (int bit = 0; bit < 2; bit++) {
    vector<int> p = crossing(bit ? B : A, k - 1);
    for (int u = 0; u < m; u++) { int v = u; for (int i = 0; i < c; i++) v = p[v]; r[bit * m + u] = (1 - bit) * m + v; }
  }
  return r;
}
int main(int argc, char** argv) {
  if (argc != 5) return 1;
  A = atoi(argv[1]); B = atoi(argv[2]); int H = atoi(argv[3]); N = atoi(argv[4]);
  int S = 1 << N; double s = A + B;
  vector<int> g[2] = {crossing(A, N), crossing(B, N)};
  vector<double> mu[2];
  for (int e = 0; e < 2; e++) for (int z = 0; z < S; z++) {
    Word w(1, e ? B : A);
    for (int i = 0; i < N; i++) w = expand(w, (z >> (N - 1 - i)) & 1 ? B : A);
    double t = 0; for (int x : w) t += x;
    mu[e].push_back(t / ((e ? B : A) * pow(s, N)));
  }
  printf("letters %d,%d  n=%d  2^(n+1) S_h(n)/g(h)\n  h     g(h)   fair columns  length law\n", A, B, N);
  double before = 0;
  for (int h = 1; h <= H; h++) {
    double fair = 0, len = 0, mean = 0;
    for (int id = 0; id < 2 << h; id++) {
      Word w(1, id >> h ? B : A);
      vector<int> cut;
      for (int i = 0; i < h; i++) {
        if (i == 0) for (int k = 1; k < w[0]; k++) cut.push_back(k);
        else { vector<int> at(1, 0); for (int x : w) at.push_back(at.back() + x); for (int& c : cut) c = at[c]; }
        w = expand(w, (id >> (h - 1 - i)) & 1 ? B : A);
      }
      int L = w.size();
      mean += L * log((double)L);
      if (cut.empty()) continue;
      for (int z = 0; z < S; z++) {
        vector<vector<int>> group(2 * S);      // places with the same letter and column
        vector<int> used;
        int c = z;
        for (int j = 0; j < L; j++) {
          int e = w[j] == B, key = 2 * c + e;
          if (group[key].empty()) used.push_back(key);
          group[key].push_back(j);
          c = g[e][c];
        }
        for (int key : used) {
          auto& v = group[key]; double t = 0;
          for (size_t x = 0; x < v.size(); x++) for (size_t y = x + 1; y < v.size(); y++) {
            bool cross = false;
            for (int k : cut) cross |= v[x] < k && k <= v[y];
            if (cross) t += 1.0 / (v[y] - v[x]);
          }
          fair += t / S; len += t * mu[key & 1][key >> 1];
        }
      }
    }
    double T = 2 * pow(s, h);
    mean /= T;
    printf("%3d  %.5f      %7.4f     %7.4f\n", h, mean - before, fair / T * 2 * S / (mean - before), len / T * 2 * S / (mean - before));
    before = mean;
    fflush(stdout);
  }
}
