// Numerical data for section 7 of the note; no proof uses them.
//   ./gaps kappa n           the odd gap kappa_n of the walk by A, A^-1, B, B^-1 on n colours
//   ./gaps delta n J1 J2 ..  the odd gap delta_n of the two-step loss with the weight W_J, J = J1, J2, ... <= n
// Lanczos iteration in double precision. A printed gap is 1 minus a Ritz value, so up to rounding it is an UPPER estimate of the true gap.
// Build: g++ -O2 -o gaps gaps.cpp
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <vector>
using namespace std;
typedef unsigned u32;
typedef vector<u32> V;
typedef vector<double> D;
static double topT(const D &a, const D &b) {
  int k = a.size();
  double lo = -3, hi = 3;
  for (int it = 0; it < 100; it++) {
    double x = (lo + hi) / 2, d = 1;
    int neg = 0;
    for (int i = 0; i < k; i++) {
      d = a[i] - x - (i ? b[i - 1] * b[i - 1] / d : 0);
      if (d == 0) d = 1e-300;
      if (d < 0) neg++;
    }
    if (neg == k)
      hi = x;
    else
      lo = x;
  }
  return hi;
}
static void odd(D &x) {
  for (size_t i = 0; i < x.size(); i += 2) {
    double t = (x[i] - x[i + 1]) / 2;
    x[i] = t;
    x[i + 1] = -t;
  }
}
static double lanczos(size_t N, function<void(const D &, D &)> op, int maxit, int *its) {
  D v(N), u(N, 0.), w(N);
  unsigned long long s = 88172645463325252ull;
  for (auto &x : v) {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    x = (double)(s >> 11) / 9e15 - .5;
  }
  odd(v);
  double n = 0;
  for (double x : v) n += x * x;
  n = sqrt(n);
  for (double &x : v) x /= n;
  D a, b;
  double old = -9;
  for (int i = 0; i < maxit; i++) {
    op(v, w);
    odd(w);
    double al = 0;
    for (size_t j = 0; j < N; j++) al += v[j] * w[j];
    a.push_back(al);
    double be = 0;
    for (size_t j = 0; j < N; j++) {
      w[j] -= al * v[j] + (i ? b[i - 1] * u[j] : 0);
      be += w[j] * w[j];
    }
    be = sqrt(be);
    if (i % 10 == 9) {
      double t = topT(a, b);
      *its = i + 1;
      if (fabs(t - old) < 1e-9) return t;
      old = t;
    }
    if (be < 1e-13) return topT(a, b);
    b.push_back(be);
    for (size_t j = 0; j < N; j++) {
      u[j] = v[j];
      v[j] = w[j] / be;
    }
  }
  b.resize(a.size() - 1);
  return topT(a, b);
}
int main(int c, char **v) {
  int n = atoi(v[2]);
  vector<V> As{V{0}}, Bs{V{0}};
  for (int i = 0; i <= n; i++) {
    V &A = As[i], &B = Bs[i];
    size_t m = A.size();
    V a(2 * m), b(2 * m);
    for (size_t x = 0; x < m; x++) {
      a[x] = m + A[x];
      a[m + x] = B[x];
      b[x] = m + A[A[x]];
      b[m + x] = B[B[x]];
    }
    As.push_back(a);
    Bs.push_back(b);
    if (i >= 1 && i < n - 1) {
      V().swap(As[i - 1]);
      V().swap(Bs[i - 1]);
    }
  }
  int it = 0;
  if (!strcmp(v[1], "kappa")) {
    V &A = As[n], &B = Bs[n];
    size_t N = A.size();
    double t = lanczos(
        N,
        [&](const D &x, D &y) {
          for (size_t i = 0; i < N; i++) y[i] = .25 * (x[A[i]] + x[B[i]]);
          for (size_t i = 0; i < N; i++) {
            y[A[i]] += .25 * x[i];
            y[B[i]] += .25 * x[i];
          }
        },
        3000, &it);
    printf("kappa n=%d %.6f\n", n, 1 - t);
    return 0;
  }
  // delta: the lengths L_J on the first J+1 symbols of a key of depth n
  auto lens = [&](int J) {
    V A{0}, B{0}, L{1, 1};
    for (int j = 0; j < J; j++) {
      size_t m = A.size();
      V N(4 * m);
      for (size_t y = 0; y < 2 * m; y++) {
        size_t s = y / m, x = y % m, Ty = s * m + (s ? B[x] : A[x]);
        N[y] = L[y];
        N[2 * m + y] = L[y] + L[Ty];
      }
      L.swap(N);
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
    return L;
  };
  auto T = [&](int d, size_t y) -> size_t {
    size_t m = (size_t)1 << d;
    return y < m ? As[d][y] : m + Bs[d][y - m];
  };
  size_t N = (size_t)2 << n;
  for (int q = 3; q < c; q++) {
    int J = atoi(v[q]);
    V L = lens(J);
    double sc = pow(1.5, J);
    D r(N);
    for (size_t y = 0; y < N; y++) r[y] = L[y >> (n - J)] / sc;
    auto F = [&](const D &x, D &z, int d) {
      size_t M = (size_t)2 << d;
      z.assign(2 * M, 0.);
      for (size_t y = 0; y < M; y++) {
        z[y] = x[y];
        z[M + y] = x[y] + x[T(d, y)];
      }
    };
    auto Ft = [&](const D &z, D &x, int d) {
      size_t M = (size_t)2 << d;
      x.assign(M, 0.);
      for (size_t y = 0; y < M; y++) {
        x[y] += z[y] + z[M + y];
        x[T(d, y)] += z[M + y];
      }
    };
    D p, W, sr(N);
    F(r, p, n);
    F(p, W, n + 1);
    for (double &x : W) x = 1 / (9 * x);
    for (size_t y = 0; y < N; y++) sr[y] = sqrt(r[y]);
    double t = lanczos(
        N,
        [&](const D &x, D &y) {
          D g(N), a, b;
          for (size_t i = 0; i < N; i++) g[i] = sr[i] * x[i];
          F(g, a, n);
          F(a, b, n + 1);
          for (size_t i = 0; i < b.size(); i++) b[i] *= W[i];
          Ft(b, a, n + 1);
          Ft(a, y, n);
          for (size_t i = 0; i < N; i++) y[i] *= sr[i];
        },
        600, &it);
    printf("delta n=%d J=%d %.6f\n", n, J, 1 - t);
    fflush(stdout);
  }
}
