// U(n,n): the probability that the n-type of a random site occurs only once in its cell of height 2n. Exact integers.
// Row n of the tile is U = W_n(T'); cell i of the tile has the type (U_i; x_i), x_i = g_n(U_0...U_{i-1})s. Weight of a cell: its length; total 2*9^n.
// Usage: unique n1 n2. Bit j of a column is 1 if its entry number j+1 is 2.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
typedef std::vector<unsigned char> W;
static W ex(const W& w, int c) { W o; for (int z : w) { for (int k = 0; k < z; k++) o.push_back(c); c = 3 - c; } return o; }
int main(int argc, char** argv) {
    int a = argc > 1 ? atoi(argv[1]) : 1, b = argc > 2 ? atoi(argv[2]) : 9;
    for (int n = a; n <= b; n++) {
        const uint32_t N = 1u << n;
        std::vector<uint32_t> len[2], cr[2];            // length of the cell (c;s), and the column on its right side
        std::vector<W> rows;
        for (int c = 1; c <= 2; c++) {
            len[c-1].resize(N); cr[c-1].resize(N);
            for (uint32_t s = 0; s < N; s++) {
                W w(1, c); uint32_t r = 0;
                for (int j = 0; j < n; j++) { int bit = s >> j & 1; if (w.size() & 1) bit ^= 1; r |= uint32_t(bit) << j; w = ex(w, 1 + (s >> j & 1)); }
                len[c-1][s] = w.size(); cr[c-1][s] = r; rows.push_back(w);
            }
        }
        std::vector<uint32_t> cnt(2 * N, 0);
        uint64_t one = 0, all = 0;
        for (const W& U : rows) for (uint32_t s = 0; s < N; s++) {
            uint32_t x = s;
            for (int z : U) { cnt[(z - 1) * N + x]++; x = cr[z-1][x]; }
            x = s;
            for (int z : U) { uint32_t m = len[z-1][x]; all += m; if (cnt[(z - 1) * N + x] == 1) one += m; x = cr[z-1][x]; }
            x = s;
            for (int z : U) { cnt[(z - 1) * N + x] = 0; x = cr[z-1][x]; }
        }
        uint64_t tot = 2; for (int i = 0; i < n; i++) tot *= 9;
        printf("n = %d: total mass 2*9^n: %s; U(n,n) = %llu/%llu = %.6f\n", n, all == tot ? "True" : "False", (unsigned long long)one, (unsigned long long)tot, double(one) / double(tot));
        fflush(stdout);
    }
}
