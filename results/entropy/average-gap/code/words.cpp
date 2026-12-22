// Second program for the class table at J = 23 and the entropy constants, by a different method.
// The rows of the tile of every key are WRITTEN OUT as words down to row 17 (row 19 for L_25); the last six rows come from a table that is
// also made by writing words out. A colour changes when a letter is crossed exactly when the row above has odd length.
// Neither the recursion for A and B nor the recursion for L_n is used.
// Class table: every inequality is cross-multiplied in 128-bit integers. There is no division and no rounding.
// Entropy: log and exp are enclosed in fixed point (62 bits after the point) with directed rounding.
// Build: g++ -O2 -pthread -o words words.cpp ; run: ./words certificate.txt   (two threads, under 1 GB, about 1 minute)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned u32;
typedef unsigned char u8;
typedef __int128 I;
typedef long long ll;
typedef vector<u8> W;
static W expand(const W &w, int c) {
  W r;
  r.reserve(2 * w.size());
  for (u8 x : w) {
    for (int i = 0; i < x; i++) r.push_back(c);
    c = 3 - c;
  }
  return r;
} // the word with run lengths w_1, w_2, ... and first letter c
const int S = 6; // rows handled by the letter table
struct Tab {
  u32 len[3][64];
  u8 nx[3][64];
} tab;
static u32 by[64][256]; // len: letters in the last row after S expansions; nx: the colours after crossing; by: eight letters at once
static void mktab() {
  for (int x = 1; x <= 2; x++)
    for (int s = 0; s < 64; s++) {
      W w{(u8)x};
      int t = 0;
      for (int j = 0; j < S; j++) {
        int b = (s >> (S - 1 - j)) & 1;
        int nb = b ^ (w.size() & 1);
        t |= nb << (S - 1 - j);
        w = expand(w, 1 + b);
      }
      tab.len[x][s] = w.size();
      tab.nx[x][s] = t;
    }
  for (int b = 0; b < 256; b++)
    for (int s = 0; s < 64; s++) {
      u32 L = 0;
      int t = s;
      for (int i = 0; i < 8; i++) {
        int x = 1 + ((b >> i) & 1);
        L += tab.len[x][t];
        t = tab.nx[x][t];
      }
      by[s][b] = L << 6 | t;
    }
}
// J = M+S. A key is the seed bit followed by J colours. L[key]: length; G[key]: the colours after crossing
struct Out {
  vector<u32> L, G;
};
static void dfs(const W &w, int m, int M, u32 key, u32 par, Out &o) { // w = row m; par = parities of the rows 0..m-1
  if (m == M) {
    size_t nb = w.size() / 8;
    W p(nb);
    for (size_t i = 0; i < nb; i++) {
      int z = 0;
      for (int k = 0; k < 8; k++) z |= (w[8 * i + k] - 1) << k;
      p[i] = z;
    }
    for (int s = 0; s < 64; s++) {
      u32 L = 0;
      int t = s;
      for (u8 z : p) {
        u32 q = by[t][z];
        L += q >> 6;
        t = q & 63;
      }
      for (size_t i = 8 * nb; i < w.size(); i++) {
        u8 x = w[i];
        L += tab.len[x][t];
        t = tab.nx[x][t];
      }
      u32 k = (key << S) | s;
      o.L[k] = L;
      if (!o.G.empty()) {
        u32 col = key & ((1u << M) - 1);
        o.G[k] = ((col ^ par) << S) | t;
      }
    }
    return;
  }
  for (int b = 0; b < 2; b++) dfs(expand(w, 1 + b), m + 1, M, 2 * key + b, 2 * par + (w.size() & 1), o);
}
static void build(int J, bool cross, Out &o) {
  int M = J - S;
  o.L.assign((size_t)2 << J, 0);
  if (cross) o.G.assign((size_t)2 << J, 0);
  auto run = [&](int x) {
    W w{(u8)x};
    dfs(w, 0, M, x - 1, 0, o);
  };
  thread a(run, 1), b(run, 2);
  a.join();
  b.join();
}
// fixed point, unit 2^-62
const int F = 62;
const I ONE = (I)1 << F;
static void lg(ll a, ll b, I &lo, I &hi) { // enclosure of log(a/b), |log|<1: 2 atanh t, t=(a-b)/(a+b)
  ll n = a - b, d = a + b;
  bool neg = n < 0;
  if (neg) n = -n;
  I tl = ((I)n << F) / d, th = tl + 1, t2l = (tl * tl) >> F, t2h = ((th * th) >> F) + 1, pl = tl, ph = th, sl = 0, sh = 0;
  int k = 1;
  for (; k < 80 && ph > 1; k += 2) {
    sl += pl / k;
    sh += ph / k + 1;
    pl = (pl * t2l) >> F;
    ph = ((ph * t2h) >> F) + 1;
  }
  sh += 2 * ph + 2; // tail <= ph/(k(1-t^2)) with t^2 < 1/2
  lo = 2 * sl;
  hi = 2 * sh;
  if (neg) {
    I z = lo;
    lo = -hi;
    hi = -z;
  }
}
static I exphi(I x) {
  I y = (x >> 3) + 1, s = ONE, p = ONE;
  for (int k = 1; k <= 14; k++) {
    p = ((p * y) >> F) / k + 1;
    s += p;
  }
  s += 2 * p + 2;
  for (int i = 0; i < 3; i++) s = ((s >> 2) * (s >> 2) >> (F - 4)) + 100;
  return s;
} // upper bound of e^x, 0<=x<=4 (y<=1/2; squares kept < 2^127)
int main(int argc, char **argv) {
  mktab();
  map<string, vector<ll>> cap, rat, mass;
  {
    ifstream f(argc > 1 ? argv[1] : "certificate.txt");
    string l;
    while (getline(f, l)) {
      istringstream s(l);
      string k, n;
      s >> k;
      if (k != "cap" && k != "ratio" && k != "mass") continue;
      s >> n;
      vector<ll> x(16);
      for (auto &t : x) s >> t;
      (k == "cap" ? cap : k == "ratio" ? rat : mass)[n] = x;
    }
  }
  const int J = 23;
  Out o;
  build(J, true, o);
  const size_t h = (size_t)1 << J;
  const u32 *L1 = &o.L[0], *L2 = &o.L[h], *A = &o.G[0], *B = &o.G[h];
  {
    size_t bad = 0;
    for (size_t v = 0; v < h; v += 2) bad += (L1[v] != L1[v + 1]) + (L2[v] != L2[v + 1]);
    printf("last colour not read by L_23: %s\n", bad ? "NO" : "yes");
  }
  vector<u32> Ai(h, ~0u), Bi(h, ~0u);
  for (size_t v = 0; v < h; v++) {
    Ai[A[v]] = v;
    Bi[B[v]] = v;
  }
  for (size_t v = 0; v < h; v++)
    if (Ai[v] == ~0u || Bi[v] == ~0u) {
      puts("not a permutation");
      return 1;
    }
  ll p2 = 1, p3 = 1;
  for (int i = 0; i < J; i++) {
    p2 *= 2;
    p3 *= 3;
  }
  // class minima as fractions, for the printed slack
  struct Fr {
    I n, d;
  };
  auto less = [](Fr a, Fr b) { // a<b, exact, by comparing quotients and then remainders
    while (true) {
      I qa = a.n / a.d, qb = b.n / b.d;
      if (qa != qb) return qa < qb;
      a.n -= qa * a.d;
      b.n -= qb * b.d;
      if (b.n == 0) return false;
      if (a.n == 0) return true;
      Fr x{b.d, b.n}, y{a.d, a.n};
      a = x;
      b = y;
    }
  };
  auto add = [](Fr a, Fr b) -> Fr { return {a.n * b.d + b.n * a.d, a.d * b.d}; };
  map<string, vector<Fr>> mc, mr;
  for (auto &k : cap) mc[k.first] = vector<Fr>(16, Fr{(I)1 << 60, 1});
  for (auto &k : rat) mr[k.first] = vector<Fr>(16, Fr{(I)1 << 60, 1});
  size_t cf = 0, rf = 0;
  auto S1 = [&](u32 v) -> ll {
    u32 e = A[A[v]];
    return (ll)L1[v] + L1[A[v]] + L2[e] + L2[B[e]];
  };
  auto S2 = [&](u32 v) -> ll {
    u32 e = B[B[v]];
    return (ll)L2[v] + L2[B[v]] + L1[e] + L1[A[e]];
  };
  vector<ll> *cp[10], *rp[8];
  vector<Fr> *mcp[10], *mrp[8];
  const char *cn[10] = {"b", "a", "o1", "o2", "d1", "d2", "d3", "d4", "d5", "d6"}, *rn[8] = {"o1", "d1", "d2", "d3", "o2-", "d4-", "d5-", "d6-"};
  for (int i = 0; i < 10; i++) {
    cp[i] = &cap.at(cn[i]);
    mcp[i] = &mc[cn[i]];
  }
  for (int i = 0; i < 8; i++) {
    rp[i] = &rat.at(rn[i]);
    mrp[i] = &mr[rn[i]];
  }
  auto one = [&](ll x, ll y, ll s) -> Fr { return {(I)2 * x * y, s}; };
  vector<ll> load(h);
  for (size_t v = 0; v < h; v++) load[v] = 1000ll * L2[v];
  for (size_t v = 0; v < h; v++) {
    int c = v >> (J - 4);
    u32 a = A[v], b = B[v], aa = A[a], ba = B[a], baa = B[aa], bb = B[b], ab = A[b], abb = A[bb], ai = Ai[v], bi = Bi[v];
    ll s1 = S1(v), s2 = S2(v), s1a = S1(ai), s2b = S2(bi);
    Fr C[10] = {add(add(one(L2[v], L2[b], (ll)L2[v] + L2[b]), one(L2[v], L2[b], s2)), one(L2[v], L2[b], S1(Ai[ai]))),
                add(add(one(L1[v], L1[a], (ll)L1[v] + L1[a]), one(L1[v], L1[a], s1)), one(L1[v], L1[a], S2(Bi[bi]))),
                add(one(L1[v], L2[a], (ll)L1[v] + L2[a]), one(L1[v], L2[a], s1a)),
                add(one(L2[v], L1[b], (ll)L2[v] + L1[b]), one(L2[v], L1[b], s2b)),
                one(L1[v], L2[aa], s1),
                one(L1[v], L2[baa], s1),
                one(L1[v], L2[ba], s1a),
                one(L2[v], L1[bb], s2),
                one(L2[v], L1[abb], s2),
                one(L2[v], L1[ab], s2b)};
    // cap/10^4 <= C p2/p3  <=>  cap*den*p3 <= 10^4*num*p2 ; all products < 2^127 (den < 2^54, num < 2^72)
    for (int i = 0; i < 10; i++) {
      Fr f = C[i];
      if ((I)(*cp[i])[c] * f.d * p3 > (I)10000 * p2 * f.n) cf++;
      if (less(f, (*mcp[i])[c])) (*mcp[i])[c] = f;
    }
    u32 x5 = Bi[Bi[ai]], x6 = Bi[ai];
    auto q = [&](ll w, ll s) -> Fr { return {(I)2 * w, s}; };
    Fr R[8] = {add(q(L2[a], (ll)L1[v] + L2[a]), q(L2[a], s1a)),
               q(L2[aa], s1),
               q(L2[baa], s1),
               q(L2[ba], s1a),
               add(q(L2[bi], (ll)L2[bi] + L1[v]), q(L2[bi], S2(Bi[bi]))),
               q(L2[Bi[bi]], S2(Bi[bi])),
               q(L2[x5], S2(x5)),
               q(L2[x6], S2(Bi[x6]))};
    for (int i = 0; i < 8; i++) {
      Fr f = R[i];
      if ((I)(*rp[i])[c] * f.d > (I)10000 * f.n) rf++;
      if (less(f, (*mrp[i])[c])) (*mrp[i])[c] = f;
    }
    u32 to[8] = {a, aa, baa, ba, bi, Bi[bi], x5, x6};
    static const char *mn[8] = {"o1", "d1", "d2", "d3", "o2-", "d4-", "d5-", "d6-"};
    static vector<ll> *mp[8] = {0};
    if (!mp[0])
      for (int i = 0; i < 8; i++) mp[i] = &mass.at(mn[i]);
    for (int i = 0; i < 8; i++) load[to[i]] += (*mp[i])[c] * L1[v];
  }
  printf("caps violated: %zu of 10*2^23, ratios violated: %zu of 8*2^23 (exact)\n", cf, rf);
  double sl = 1e9, sr = 1e9;
  for (int i = 0; i < 10; i++)
    for (int c = 0; c < 16; c++) {
      Fr f = (*mcp[i])[c];
      sl = min(sl, (double)f.n / (double)f.d * (double)p2 / (double)p3 - (*cp[i])[c] / 1e4);
    }
  for (int i = 0; i < 8; i++)
    for (int c = 0; c < 16; c++) {
      Fr f = (*mrp[i])[c];
      sr = min(sr, (double)f.n / (double)f.d - (*rp[i])[c] / 1e4);
    }
  printf("smallest slack: caps %.2e, ratios %.2e\n", sl, sr);
  ll M = *max_element(load.begin(), load.end());
  bool okM = (I)M * p2 * 100 <= (I)232000 * p3, okE = true;
  printf("M <= 2.32: %s, M = %.6f; min L_23(2,.) = %u\n", okM ? "yes (exact)" : "NO", (double)M / 1000 * p2 / p3,
         *min_element(L2, L2 + h));
  // entropy: L_25 on seed + 24 colours (last colour dropped), L_23 on seed + 22 colours
  Out e;
  build(25, false, e);
  size_t n2 = (size_t)1 << 25;
  auto a25 = [&](size_t z) { return (ll)e.L[2 * z]; };
  auto a23 = [&](size_t z) { return (ll)o.L[2 * (z >> 2)]; };
  bool mart = true;
  for (size_t z = 0; z < n2; z += 4) mart &= a25(z) + a25(z + 1) + a25(z + 2) + a25(z + 3) == 9 * a23(z);
  // weight of a string z under the law pi: L_25/3^25
  ll T = 1;
  for (int i = 0; i < 25; i++) T *= 3;
  I tot = 0, slo = 0, shi = 0;
  for (size_t z = 0; z < n2; z++) {
    ll w = a25(z);
    tot += w;
    I lo, hi;
    lg(4 * w, 9 * a23(z), lo, hi);
    slo += w * lo;
    shi += w * hi;
  }
  double u = 1.0 / (double)ONE / (double)T;
  printf("martingale exact: %d; weights sum to one exactly: %d\nmu in [%.13e, %.13e]\n", mart, tot == (I)T, (double)slo * u, (double)shi * u);
  okE &= shi < (I)(1.0295e-7 * (double)ONE) * T;
  I ml = slo / T - 1, mh = shi / T + 1;
  for (int th100 : {273, 440}) {
    I s = 0;
    for (size_t z = 0; z < n2; z++) {
      ll w = a25(z);
      I lo, hi;
      lg(4 * w, 9 * a23(z), lo, hi);
      I y = max(hi - ml, mh - lo);
      I ex = exphi(y * th100 / 100 + 1);
      I y2 = ((y * y) >> F) + 1;
      s += (I)w * (((y2 * (ex >> 6)) >> (F - 6)) + 2 + (y2 >> (F - 6)));
    }
    okE &= s < (I)((th100 == 440 ? 2.071e-7 : 2.068e-7) * (double)ONE) * T;
    printf("V_%.2f <= %.9e\n", th100 / 100.0, (double)s * u * (1 + 1e-12));
  }
  printf("mu < 1.0295e-7, V_4.40 < 2.071e-7, V_2.73 < 2.068e-7: %s\n", okE ? "yes" : "NO");
  return cf || rf || !mart || !okM || !okE || tot != (I)T;
}
