// Lemma 2(b) of the note on parity columns, by tables of sets (second program; about 1 GiB of memory).
// Low digit first. Letters are 1,2; column bits are 0,1.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>

using Bits = uint32_t;
using Word = std::vector<int>;
constexpr int H = 12, B = 8, M = H + B;
constexpr Bits count(int n) { return Bits{1} << n; }
using Mask = std::array<uint64_t, count(H) / 64>;
std::vector<Bits> g[3];

// g_a(bu) = (1-b) g_{1+b}^a(u). The two input letters use successive powers.
void build_crossings() {
    for (int a : {1, 2}) g[a].resize(1);
    for (int j = 1; j <= M; ++j) {
        std::vector<Bits> next[3];
        for (int a : {1, 2}) next[a].resize(count(j));
        for (Bits s = 0; s < count(j); ++s) {
            Bits b = s & 1, t = s >> 1;
            for (int a : {1, 2}) {
                t = g[1+b][t];
                next[a][s] = 2*t + (1-b);
            }
        }
        for (int a : {1, 2}) g[a].swap(next[a]);
    }
}

Bits cross(int len, int a, Bits s) {
    if (len <= M) return g[a][s] & (count(len)-1);
    Bits b = s & 1, t = s >> 1;
    for (int j = 0; j < a; ++j) t = cross(len-1, 1+b, t);
    return 2*t + (1-b);
}

// Bad strings: no sequence of l-9 steps ends at nine ones.
bool force_seed() {
    std::vector<bool> bad(count(9), true);
    bad.back() = false;
    for (int l = 9; l < 31; ++l) {
        std::vector<bool> next(count(l+1));
        size_t total = 0;
        for (Bits t = 0; t < count(l); ++t) {
            if (!bad[t]) continue;
            for (Bits b : {0u, 1u}) {
                if (bad[cross(l, 1+b, t)]) {
                    next[2*t+b] = true;
                    ++total;
                }
            }
        }
        std::printf("length %d bad %zu\n", l+1, total);
        if (!total) return true;
        bad.swap(next);
    }
    return false;
}

Word expand(const Word& w, int b) {
    Word out;
    for (int a : w) {
        out.insert(out.end(), a, 1+b);
        b ^= 1;
    }
    return out;
}

int main() {
    build_crossings();
    if (!force_seed()) return 1;
    // All H-bit outputs of i steps of deletion or R, for i=0,...,B.
    std::vector<Mask> f(count(H), Mask{});
    for (Bits s = 0; s < count(H); ++s) f[s][s>>6] = uint64_t{1} << (s&63);
    for (int i = 1; i <= B; ++i) {
        std::vector<Mask> next(count(H+i));
        for (Bits s = 0; s < count(H+i); ++s) {
            Bits t = s>>1, u = cross(H+i-1, 1+(s&1), t);
            for (size_t j = 0; j < f[0].size(); ++j)
                next[s][j] = f[t][j] | f[u][j];
        }
        f.swap(next);
    }
    // The strings reached after 11 steps from a string that starts with nine ones and the digits p&1, p>>1 are those at
    // ALL cuts of the word w: w_0 is empty, w_{j+1} is the expansion of w_j plus one letter of the next colour.
    int low = count(H);
    for (int p = 0; p < 4; ++p) {
        Word w;
        for (int i = 0; i < 11; ++i) {
            int b = i < 9 ? 1 : i == 9 ? (p&1) : (p>>1);
            int next = 1 + ((b + int(w.size())) & 1);
            w = expand(w, b);
            w.push_back(next);
        }
        int least = count(H);
        for (Bits s = 0; s < count(M); ++s) {
            Mask ans = f[s];
            Bits t = s;
            for (int a : w) {
                t = g[a][t];
                for (size_t j = 0; j < ans.size(); ++j) ans[j] |= f[t][j];
            }
            int n = 0;
            for (auto x : ans) n += __builtin_popcountll(x);
            least = std::min(least, n);
        }
        low = std::min(low, least);
        std::printf("digits 10, 11 = %d %d: %zu cuts after 11 steps, least number of strings %d\n", p&1, p>>1, w.size()+1, least);
        std::fflush(stdout);
    }
    std::printf("least number of strings of 12 digits reached: %d\n", low);
    return low == 2873 ? 0 : 1;
}
