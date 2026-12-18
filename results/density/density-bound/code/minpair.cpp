// minpair.cpp: min over h-level phase states and two-letter inputs of the literal h-fold expansion length
// (letter-array model). Used only for the lifted-graph remark; h = 16 gives 496.
#include <cstdio>
#include <vector>
#include <cstdint>
using namespace std;
int main() {
  for (int h = 1; h <= 18; h++) {
    long best = 1L << 40;
    for (uint32_t s = 0; s < (1u << h); s++) for (int a = 1; a <= 2; a++) for (int b = 1; b <= 2; b++) {
      vector<int> ph(h + 1); for (int l = 1; l <= h; l++) ph[l] = ((s >> (l - 1)) & 1) ? 2 : 1;
      vector<int> w = {a, b};
      for (int l = h; l >= 1; l--) { vector<int> o; int c = ph[l]; for (int x : w) { for (int t = 0; t < x; t++) o.push_back(c); c = 3 - c; } ph[l] = c; w.swap(o); }
      if ((long)w.size() < best) best = w.size();
    }
    printf("h=%d min two-letter expansion=%ld\n", h, best); fflush(stdout);
  }
}
