// ends.cpp: M_i = max |#2 - #1| of the bottom row of i levels fed with ONE letter, over all 2^i states and both letters.
// Used for the additive constant in Theorem C (NOTE.md, section 5).  Table by doubling, about 0.8 GB for i = 25.
// Usage: ends [H=25]
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
struct Edge { uint32_t to; int32_t disc; };
int main(int argc, char** argv) {
  int H = argc > 1 ? atoi(argv[1]) : 25;
  if (H < 0 || H > 25) return 1;
  // index 2*state + (letter-1); bit j-1 of the state is set if level j writes a 2 next; with 0 levels the row is the letter itself
  vector<Edge> t = {{0, -1}, {0, 1}};
  long long sum = 1;
  printf("0 1\n");
  for (int i = 1; i <= H; i++) {
    size_t m = size_t(1) << (i - 1);
    vector<Edge> n(4 * m);
    int best = 0;
    for (size_t s = 0; s < m; s++) for (int c = 0; c < 2; c++) {        // the new top level i writes the letter c+1
      Edge u = t[2 * s + c], v = t[2 * size_t(u.to) + c];
      uint32_t flip = c ? 0 : uint32_t(m);
      Edge one = {u.to | flip, u.disc}, two = {v.to | flip, u.disc + v.disc};
      size_t z = 2 * (s + c * m);
      n[z] = one; n[z + 1] = two;
      best = max(best, max(abs(one.disc), abs(two.disc)));
    }
    t.swap(n); sum += best;
    printf("%d %d\n", i, best);
  }
  printf("sum over i = 0..%d: %lld\n", H, sum);
}
