// First program for the class table at J = 23: the lower bounds "cap" and "ratio" and the load M of certificate.txt, for all 2^24 keys,
// in integers; and the entropy constants mu and V in long double (their proved enclosures come from words.cpp).
// The maps A, B and the lengths are built from the FRONT of the key by the recursions of sections 1.1 and 2.1 of the note.
// A string of n colours is a number with n bits, the first colour on top; colour 0 is the letter 1.
// Every fraction is rounded DOWN before it is compared, so a printed "ok" is exact.
// Build: g++ -O2 -o table table.cpp ; run: ./table certificate.txt   (one core, under 1 GB, about 20 s)
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef unsigned u32;
typedef vector<u32> V;
typedef __int128 I;
typedef long double ld;
int main(int argc, char **argv) {
  const int J = 23;
  map<string, vector<long>> cap, rat, mass;
  {
    ifstream f(argc > 1 ? argv[1] : "certificate.txt");
    string l;
    while (getline(f, l)) {
      istringstream s(l);
      string k, n;
      s >> k;
      if (k != "cap" && k != "ratio" && k != "mass") continue;
      s >> n;
      vector<long> x(16);
      for (auto &t : x) s >> t;
      (k == "cap" ? cap : k == "ratio" ? rat : mass)[n] = x;
    }
  }
  if (cap.size() != 10 || rat.size() != 8 || mass.size() != 8) {
    puts("bad certificate file");
    return 1;
  }
  V A{0}, B{0}, L{1, 1}, LJ, AJ, BJ;
  for (int n = 0; n < J + 2; n++) {
    size_t m = A.size();
    V N(4 * m);
    for (size_t y = 0; y < 2 * m; y++) {
      size_t s = y / m, x = y % m, Ty = s * m + (s ? B[x] : A[x]);
      N[y] = L[y];
      N[2 * m + y] = L[y] + L[Ty];
    }
    if (n == J) {
      LJ = L;
      AJ = A;
      BJ = B;
    }
    L.swap(N);
    if (n < J + 1) {
      V a(2 * m), b(2 * m);
      for (size_t x = 0; x < m; x++) {
        a[x] = m + A[x];
        a[m + x] = B[x];
        b[x] = m + A[A[x]];
        b[m + x] = B[B[x]];
      }
      A.swap(a);
      B.swap(b);
    }
  }
  V().swap(A);
  V().swap(B);
  A.swap(AJ);
  B.swap(BJ);
  const size_t h = A.size();
  const int sh = J - 4;
  V Ai(h), Bi(h);
  for (size_t x = 0; x < h; x++) {
    Ai[A[x]] = x;
    Bi[B[x]] = x;
  }
  for (size_t x = 0; x < h; x++)
    if (A[Ai[x]] != x || B[Bi[x]] != x) {
      puts("not a permutation");
      return 1;
    }
  auto l1 = [&](size_t x) -> I { return LJ[x]; };
  auto l2 = [&](size_t x) -> I { return LJ[h + x]; };
  I p2 = 1, p3 = 1;
  for (int i = 0; i < J; i++) {
    p2 *= 2;
    p3 *= 3;
  }                                                                            // the weight of a key is L*p2/p3
  const long U = 1000000000;                                                   // lower bounds in units 1/U
  auto fr = [&](I a, I b, I S) -> I { return 2 * a * b * p2 * U / (S * p3); }; // floor of 2ab/S in weights
  auto S1 = [&](size_t v) -> I {
    size_t e = A[A[v]];
    return l1(v) + l1(A[v]) + l2(e) + l2(B[e]);
  }; // total weight of the list of the grandparent 2(2y), y = (1,v)
  auto S2 = [&](size_t v) -> I {
    size_t e = B[B[v]];
    return l2(v) + l2(B[v]) + l1(e) + l1(A[e]);
  }; // the same for y = (2,v)
  map<string, vector<I>> cm, rm;
  for (auto &k : cap) cm[k.first] = vector<I>(16, (I)1 << 100);
  for (auto &k : rat) rm[k.first] = vector<I>(16, (I)1 << 100);
  I Mx = 0;
  auto lo = [](I &a, I b) {
    if (b < a) a = b;
  };
  for (size_t v = 0; v < h; v++) {
    int c = v >> sh;
    size_t a = A[v], b = B[v], aa = A[a], ba = B[a], baa = B[aa], bb = B[b], ab = A[b], abb = A[bb];
    I s1 = S1(v), s2 = S2(v), s1a = S1(Ai[v]), s2b = S2(Bi[v]);
    lo(cm["b"][c], fr(l2(v), l2(b), l2(v) + l2(b)) + fr(l2(v), l2(b), s2) + fr(l2(v), l2(b), S1(Ai[Ai[v]])));
    lo(cm["a"][c], fr(l1(v), l1(a), l1(v) + l1(a)) + fr(l1(v), l1(a), s1) + fr(l1(v), l1(a), S2(Bi[Bi[v]])));
    lo(cm["o1"][c], fr(l1(v), l2(a), l1(v) + l2(a)) + fr(l1(v), l2(a), s1a));
    lo(cm["o2"][c], fr(l2(v), l1(b), l2(v) + l1(b)) + fr(l2(v), l1(b), s2b));
    lo(cm["d1"][c], fr(l1(v), l2(aa), s1));
    lo(cm["d2"][c], fr(l1(v), l2(baa), s1));
    lo(cm["d3"][c], fr(l1(v), l2(ba), s1a));
    lo(cm["d4"][c], fr(l2(v), l1(bb), s2));
    lo(cm["d5"][c], fr(l2(v), l1(abb), s2));
    lo(cm["d6"][c], fr(l2(v), l1(ab), s2b));
    // conductance / w1(v) for the eight links of (1,v) to seed 2
    size_t bi = Bi[v], bbi = Bi[bi], x5 = Bi[Bi[Ai[v]]], x6 = Bi[Ai[v]];
    auto q = [&](I w, I S) -> I { return 2 * w * U / S; };
    lo(rm["o1"][c], q(l2(a), l1(v) + l2(a)) + q(l2(a), s1a));
    lo(rm["d1"][c], q(l2(aa), s1));
    lo(rm["d2"][c], q(l2(baa), s1));
    lo(rm["d3"][c], q(l2(ba), s1a));
    lo(rm["o2-"][c], q(l2(bi), l2(bi) + l1(v)) + q(l2(bi), S2(bbi)));
    lo(rm["d4-"][c], q(l2(bbi), S2(bbi)));
    lo(rm["d5-"][c], q(l2(x5), S2(x5)));
    lo(rm["d6-"][c], q(l2(x6), S2(Bi[x6])));
    // the load of the key (2,v) in Lemma 3
    auto P = [&](const char *n, size_t y) -> I { return (I)mass[n][y >> sh] * l1(y); };
    I t = 1000 * l2(v) + P("o1", Ai[v]) + P("o2-", b) + P("d1", Ai[Ai[v]]) + P("d2", Ai[Ai[bi]]) + P("d3", Ai[bi]) + P("d4-", bb) + P("d5-", abb) +
          P("d6-", ab);
    Mx = max(Mx, t);
  }
  bool ok = true;
  for (auto &k : cap)
    for (int c = 0; c < 16; c++)
      if ((I)k.second[c] * (U / 10000) > cm[k.first][c]) {
        ok = false;
        printf("cap %s %d fails\n", k.first.c_str(), c);
      }
  printf("caps: %s\n", ok ? "ok (all 160)" : "FAIL");
  bool o2 = true;
  for (auto &k : rat)
    for (int c = 0; c < 16; c++)
      if ((I)k.second[c] * (U / 10000) > rm[k.first][c]) {
        o2 = false;
        printf("ratio %s %d fails\n", k.first.c_str(), c);
      }
  printf("ratios: %s\n", o2 ? "ok (all 128)" : "FAIL");
  bool o3 = Mx * p2 * 100 <= (I)232 * 1000 * p3;
  printf("M <= 2.32: %s (max %.6f)\n", o3 ? "ok" : "FAIL", (double)Mx / 1000 * (double)p2 / (double)p3);
  u32 mn2 = *min_element(LJ.begin() + h, LJ.end()), mxx = *max_element(LJ.begin(), LJ.end());
  printf("min L_23 on seed 2 = %u, max L_23 = %u\n", mn2, mxx);
  // entropy constants, over the first 25 symbols
  size_t n2 = (size_t)1 << (J + 2);
  auto L2 = [&](size_t z) { return (long)L[2 * z]; };
  auto L0 = [&](size_t z) { return (long)LJ[2 * (z >> 2)]; };
  bool mart = true;
  for (size_t z = 0; z < n2; z += 4) mart &= (L2(z) + L2(z + 1) + L2(z + 2) + L2(z + 3) == 9 * L0(z));
  ld q = powl(1.5L, J + 2), mu = 0, s2 = 0, mx = 0;
  for (size_t z = 0; z < n2; z++) {
    ld ph = log1pl((ld)(4 * L2(z) - 9 * L0(z)) / (9 * L0(z))), w = L2(z) / q / n2;
    mu += w * ph;
    s2 += w * ph * ph;
    mx = max(mx, fabsl(ph));
  }
  printf("martingale (exact): %d  mu = %.8Le  Var = %.7Le  max|phi| = %.4Lf\n", mart, mu, s2 - mu * mu, mx);
  for (ld th : {2.73L, 4.4L}) {
    ld Vt = 0;
    for (size_t z = 0; z < n2; z++) {
      ld y = log1pl((ld)(4 * L2(z) - 9 * L0(z)) / (9 * L0(z))) - mu;
      Vt += L2(z) / q / n2 * y * y * expl(th * fabsl(y));
    }
    printf("theta = %.2Lf  V = %.6Le\n", th, Vt);
  }
  return !(ok && o2 && o3 && mart);
}
