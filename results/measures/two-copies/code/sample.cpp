// Samples for the tables of the note: copies of the word x[s, s+n) in long finite rows. Fixed seeds.
//   sample rows P Q MODEL H rows starts seed nmax   words of length 1, 2, 4, ..., nmax in `rows` rows (sorting of hashes)
//   sample K len N nmax kappa1 kappa2 ...            the first len letters of the Kolakoski sequence 1221121..., sites i < N,
//                                                   near copies: the copy at i and its next kappa - 1 copies
//   sample stop H rows starts seed j1 j2 ...        letters 1, 2: the word ends at the j-th fork
//   sample long H starts seed n1 n2 ...             letters 1, 2: one very long row, forward search
// A row is the last row of a tile of height H: a letter is expanded H times, and each first letter is chosen with
// probability proportional to the letter sum of the row it gives. MODEL 1 is the periodic control, in which the length
// of a run is its own letter. Label of the place p: (p mod 2, x_0 + ... + x_{p-1} mod 2).
// Copies are found by 64-bit hashes modulo 2^61 - 1; collisions are neglected.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
#include <string.h>
using namespace std;
typedef unsigned long long ull;
typedef vector<char> Row;

mt19937_64 rng;
double unit() { return (rng() >> 11) * 0x1p-53; }
int val[2] = {1, 2};
bool model = false;

Row tile(int H) {  // entries 0, 1 stand for the letters val[0], val[1] until the end
  Row w(1, (char)(model ? rng() & 1 : unit() * (val[0] + val[1]) >= val[0])), a;
  for (int h = 0; h < H; h++) {
    double s[2] = {0, 0};
    for (int f = 0; f < 2; f++) {
      int c = f;
      for (char x : w) { s[f] += model ? val[c] : (double)val[(int)x] * val[c]; c ^= 1; }
    }
    int c = unit() * (s[0] + s[1]) >= s[0];
    a.clear();
    for (char x : w) { a.insert(a.end(), val[model ? c : (int)x], (char)c); c ^= 1; }
    w.swap(a);
  }
  for (char &x : w) x = (char)val[(int)x];
  return w;
}

Row kolakoski(long n) {
  Row k = {1, 2, 2};
  for (long i = 2; (long)k.size() < n; i++) {
    char nx = k.back() == 1 ? 2 : 1;
    for (int r = 0; r < k[i] && (long)k.size() < n; r++) k.push_back(nx);
  }
  return k;
}

vector<unsigned char> labels(const Row &x) {
  vector<unsigned char> z(x.size() + 1);
  int a = 0, b = 0;
  for (size_t p = 0; p <= x.size(); p++) {
    z[p] = (unsigned char)(a | b << 1);
    if (p < x.size()) { a ^= 1; b ^= x[p] & 1; }
  }
  return z;
}
// one more bit: with s = x_0 - x_1 + x_2 - ... over the first p letters, the bit [s mod 4 is 2 or 3]. For two places with
// equal labels it differs exactly if the alternating sum between them is 2 modulo 4.
vector<unsigned char> alternating(const Row &x) {
  vector<unsigned char> b(x.size() + 1);
  int s = 0;
  for (size_t p = 0; p <= x.size(); p++) {
    b[p] = (unsigned char)(s >> 1);
    if (p < x.size()) s = (s + (p & 1 ? 4 - x[p] % 4 : x[p])) & 3;
  }
  return b;
}
bool distinct(int a, int b, int c) { return a != b && b != c && a != c; }

const ull MOD = (1ULL << 61) - 1;
ull mul(ull a, ull b) {
  __uint128_t c = (__uint128_t)a * b;
  ull r = (ull)(c & MOD) + (ull)(c >> 61);
  return r >= MOD ? r - MOD : r;
}

const int RANK[3] = {1, 3, 5};
struct Line { long kept[3] = {0, 0, 0}, good[3] = {0, 0, 0}, gap[4] = {0, 0, 0, 0}; double odd = 0, oddw = 0, all = 0, allw = 0, alt = 0, altw = 0, sites = 0; };
Line line[20];

void process(const Row &x, long starts, long nmax) {
  long L = x.size();
  vector<unsigned char> z = labels(x), al = alternating(x);
  vector<ull> pre(L + 1, 0);
  const ull B = 1234567890123456789ULL % MOD;
  for (long p = 0; p < L; p++) pre[p + 1] = (mul(pre[p], B) + (ull)x[p]) % MOD;
  ull pw = B;  // B^n
  vector<pair<ull, unsigned>> h;
  vector<int> next;
  int q = 0;
  for (long n = 1; n <= nmax; n *= 2, q++, pw = mul(pw, pw)) {
    long M = L - n + 1;
    h.resize(M);
    for (long s = 0; s < M; s++) h[s] = {(pre[s + n] + MOD - mul(pre[s], pw)) % MOD, (unsigned)s};
    sort(h.begin(), h.end());
    next.assign(M, -1);
    Line &l = line[q];
    for (long i = 0, j; i < M; i = j) {
      double c[4] = {0, 0, 0, 0}, d[4] = {0, 0, 0, 0};
      for (j = i; j < M && h[j].first == h[i].first; j++) {
        c[z[h[j].second]]++;
        d[z[h[j].second]] += al[h[j].second];
        if (j > i) next[h[j - 1].second] = h[j].second;
      }
      double N = j - i;
      if (N >= 2) {  // two different copies at random
        double o = c[1] + c[3];
        l.odd += N * 2 * o * (N - o) / (N * (N - 1));
        l.oddw += N;
      }
      for (int g = 0; g < 4; g++)
        if (c[g] >= 2) {  // two different copies with equal labels
          l.alt += 2 * d[g] * (c[g] - d[g]) / (c[g] - 1);
          l.altw += c[g];
        }
      if (N >= 3) {  // three different copies at random, weighted by the number of copies
        double e = c[0] * c[1] * c[2] + c[0] * c[1] * c[3] + c[0] * c[2] * c[3] + c[1] * c[2] * c[3];
        l.all += N * 6 * e / (N * (N - 1) * (N - 2));
        l.allw += N;
      }
    }
    l.sites += M;
    for (long t = 0; t < starts; t++) {
      long s = rng() % M;
      for (int r = 0; r < 3; r++) {
        long p[3] = {s, s, s};
        for (int e = 1; e < 3 && p[e - 1] >= 0; e++) {
          p[e] = p[e - 1];
          for (int j = 0; j < RANK[r] && p[e] >= 0; j++) p[e] = next[p[e]];
          if (p[e] < 0) p[2] = -1;
        }
        if (p[2] < 0) continue;
        l.kept[r]++;
        l.good[r] += distinct(z[s], z[p[1]], z[p[2]]);
        if (r == 0) l.gap[z[s] ^ z[p[1]]]++;
      }
    }
  }
}

void print(long nmax, long total) {
  printf("    n | random copies in the row: odd distance, three labels, alternating sum 2 mod 4 at equal labels (share of sites used) |"
         " ranks k, 2k: three labels (share of starts kept) for k = 1, 3, 5 | next copy: label difference 00 10 01 11\n");
  int q = 0;
  for (long n = 1; n <= nmax; n *= 2, q++) {
    Line &l = line[q];
    printf("%5ld | %.4f (%.2f) %.4f (%.2f) %.4f (%.2f) |", n, l.odd / l.oddw, l.oddw / l.sites, l.all / l.allw, l.allw / l.sites,
           l.alt / l.altw, l.altw / l.sites);
    for (int r = 0; r < 3; r++)
      if (l.kept[r] >= 500) printf(" %.4f (%.2f)", l.good[r] / (double)l.kept[r], l.kept[r] / (double)total);
      else printf(" - (%.2f)", l.kept[r] / (double)total);
    printf(" |");
    for (int g = 0; g < 4; g++) printf(" %.3f", l.kept[0] ? l.gap[g] / (double)l.kept[0] : 0.0);
    printf("\n");
  }
}

// S: two of the kappa copies, drawn with replacement, have an odd distance. T: three have pairwise different labels.
// Sites with fewer copies in the row count as failures. Mean over all sites i < N.
void near(const Row &x, long N, long nmax, const vector<int> &kappa) {
  long L = x.size();
  vector<unsigned char> z = labels(x);
  vector<ull> pre(L + 1, 0);
  const ull B = 1234567890123456789ULL % MOD;
  for (long p = 0; p < L; p++) pre[p + 1] = (mul(pre[p], B) + (ull)x[p]) % MOD;
  ull pw = B;
  vector<pair<ull, unsigned>> h;
  printf("    n | next copy odd, next two copies: three labels (share of sites with two later copies)");
  for (int k : kappa) printf(" | kappa=%d: S, T (share of sites with kappa copies)", k);
  printf("\n");
  for (long n = 1; n <= nmax; n *= 2, pw = mul(pw, pw)) {
    long M = L - n + 1;
    h.resize(M);
    for (long s = 0; s < M; s++) h[s] = {(pre[s + n] + MOD - mul(pre[s], pw)) % MOD, (unsigned)s};
    sort(h.begin(), h.end());
    long two = 0, odd = 0, three = 0;
    for (long i = 0; i + 2 < M; i++)
      if (h[i].second < N && h[i].first == h[i + 2].first) {
        int a = z[h[i].second], b = z[h[i + 1].second], d = z[h[i + 2].second];
        two++; odd += (a ^ b) & 1; three += distinct(a, b, d);
      }
    printf("%5ld | %.4f %.4f (%.3f)", n, odd / (double)N, three / (double)N, two / (double)N);
    for (int k : kappa) {
      double S = 0, T = 0, kept = 0, c[4] = {0, 0, 0, 0}, K = k;
      for (long i = 0; i < k && i < M; i++) c[z[h[i].second]]++;
      for (long i = 0; i + k <= M; i++) {
        if (h[i].second < N && h[i].first == h[i + k - 1].first) {
          double o = c[1] + c[3];
          kept++;
          S += 2 * o * (K - o) / (K * K);
          T += 6 * (c[0] * c[1] * c[2] + c[0] * c[1] * c[3] + c[0] * c[2] * c[3] + c[1] * c[2] * c[3]) / (K * K * K);
        }
        c[z[h[i].second]]--;
        if (i + k < M) c[z[h[i + k].second]]++;
      }
      printf(" | %.4f %.4f (%.3f)", S / N, T / N, kept / N);
    }
    printf("\n");
  }
}

// is w a smooth word over 1, 2?
bool smooth(string w) {
  while (!w.empty()) {
    string r;
    for (size_t i = 0, j; i < w.size(); i = j) {
      for (j = i; j < w.size() && w[j] == w[i]; j++) {}
      if (j - i > 2) return false;
      r += (char)(j - i);
    }
    if (r[0] == 1) r.erase(0, 1);
    if (!r.empty() && r.back() == 1) r.pop_back();
    w = r;
  }
  return true;
}

long find(const Row &x, long from, long s, long n) {
  if (from + n > (long)x.size()) return -1;
  const char *p = (const char *)memmem(x.data() + from, x.size() - from, x.data() + s, n);
  return p ? p - x.data() : -1;
}

int main(int c, char **v) {
  string mode = v[1];
  if (mode == "K") {
    long len = atol(v[2]), N = atol(v[3]), nmax = atol(v[4]);
    vector<int> kappa;
    for (int a = 5; a < c; a++) kappa.push_back(atoi(v[a]));
    printf("Kolakoski sequence, sites i < %ld, copies in the first %ld letters\n", N, len);
    near(kolakoski(len), N, nmax, kappa);
  } else if (mode == "rows") {
    long nmax, starts, rows = 1;
    val[0] = atoi(v[2]); val[1] = atoi(v[3]); model = atoi(v[4]);
    int H = atoi(v[5]);
    rows = atol(v[6]); starts = atol(v[7]); rng.seed(atol(v[8])); nmax = atol(v[9]);
    double len = 0;
    for (long r = 0; r < rows; r++) { Row x = tile(H); len += x.size(); process(x, starts, nmax); }
    printf("%sletters %d, %d: %ld rows of height %d, mean length %.0f, %ld starts in each\n",
           model ? "periodic control, " : "", val[0], val[1], rows, H, len / rows, starts);
    print(nmax, rows * starts);
  } else if (mode == "stop") {
    int H = atoi(v[2]);
    long rows = atol(v[3]), starts = atol(v[4]);
    rng.seed(atol(v[5]));
    vector<Row> xs;
    for (long r = 0; r < rows; r++) xs.push_back(tile(H));
    printf("letters 1, 2: %ld rows of height %d, %ld starts in each; the word ends at the j-th fork, ranks 1 and 2\n", rows, H, starts);
    for (int a = 6; a < c; a++) {
      int J = atoi(v[a]);
      long kept = 0, all3 = 0, diff = 0, good = 0;
      double len = 0;
      for (const Row &x : xs) {
        vector<unsigned char> z = labels(x);
        for (long t = 0; t < starts; t++) {
          long s = rng() % (x.size() / 2), n = 0;
          for (int j = 0; j < J;) {
            n++;
            string w(x.begin() + s, x.begin() + s + n);
            j += smooth(w + (char)1) && smooth(w + (char)2);
          }
          len += n;
          long p = find(x, s + 1, s, n), q = p < 0 ? -1 : find(x, p + 1, s, n);
          if (q < 0 || p + n >= (long)x.size()) continue;
          bool A = distinct(z[s], z[p], z[q]), D = x[s + n] != x[p + n];
          kept++; all3 += A; diff += D; good += A && D;
        }
      }
      printf("j=%2d mean length %.1f, kept %ld: success %.4f, three labels %.4f, next letters differ %.4f\n", J,
             len / (rows * starts), kept, good / (double)kept, all3 / (double)kept, diff / (double)kept);
    }
  } else {
    int H = atoi(v[2]);
    long starts = atol(v[3]);
    rng.seed(atol(v[4]));
    Row x = tile(H);
    vector<unsigned char> z = labels(x);
    printf("letters 1, 2: one row of height %d with %zu letters, %ld starts; ranks 1 and 2\n", H, x.size(), starts);
    for (int a = 5; a < c; a++) {
      long n = atol(v[a]), kept = 0, good = 0, g[4] = {0, 0, 0, 0};
      double dist = 0;
      for (long t = 0; t < starts; t++) {
        long s = rng() % (x.size() - n), p = find(x, s + 1, s, n), q = p < 0 ? -1 : find(x, p + 1, s, n);
        if (q < 0) continue;
        kept++; dist += p - s; g[z[s] ^ z[p]]++;
        good += distinct(z[s], z[p], z[q]);
      }
      printf("n=%ld kept %ld: success %.3f, first gap 00 10 01 11: %.3f %.3f %.3f %.3f, mean first distance %.2g\n", n, kept,
             good / (double)kept, g[0] / (double)kept, g[1] / (double)kept, g[2] / (double)kept, g[3] / (double)kept, dist / kept);
      fflush(stdout);
    }
  }
}
