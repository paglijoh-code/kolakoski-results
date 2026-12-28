// Scan complete fourth-generation pairs from the right. Use 64-bit size_t.
// ./scan Q generates P^4(Q) letters using one bit per letter, plus
// last-visit tables. No claim about returns beyond the prefix.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Int = std::int64_t;

struct Word {
    std::vector<unsigned char> bits{6}; // 1,2,2 (little-endian)
    Int len = 3, run = 2;
    int operator[](Int i) const {
        return 1 + ((bits[i/8] >> (i%8)) & 1);
    }
    Int extend(Int goal) {
        bits.resize((2*goal + 7)/8);
        while (run < goal) {
            int count = (*this)[run];
            if (run%2) {
                bits[len/8] |= 1u << (len%8);
                if (count == 2) bits[(len+1)/8] |= 1u << ((len+1)%8);
            }
            len += count;
            ++run;
        }
        return len;
    }
};
struct Visit { Int at, image; };
struct Tracker {
    Int h = 0;
    std::vector<Visit> next;
    Tracker(Int n, Int m) : next(1, Visit{n,m}) {}
    Visit push(int step, Visit v) {
        h -= step;
        auto key = static_cast<std::size_t>(h<0 ? -2*h-1 : 2*h);
        if (key >= next.size()) next.resize(key+1, Visit{-1,-1});
        auto old = next[key];
        next[key] = v;
        return old;
    }
};
int main(int argc, char** argv) {
    if (argc != 2) return 1;
    Int Q = std::stoll(argv[1]);
    if (Q < 3 || Q > 5000000000LL) return 1;
    Word a;
    std::array<Int,5> s{Q};
    for (int j=1; j<=4; ++j) s[j]=a.extend(s[j-1]);
    const auto N=s[4];
    std::cout<<"Q "<<Q<<" N "<<N<<std::endl;
    Tracker top(Q,N), bottom(N,N);
    Int best=0, bp=0, bq=0, bd=0, bt=0, be=0;
    for (Int q=Q-1; q>=0; --q) {
        auto prev=s;
        s[0]=q;
        for (int j=1; j<=4; ++j)
            for (auto i=s[j-1]; i<prev[j-1]; ++i) s[j]-=a[i];
        Visit t=top.push(2*a[q]-3,{q,s[4]});
        for (auto p=prev[4]-1; p>=s[4]; --p) {
            auto u=bottom.push(2*a[p]-3,{p,0});
            if (t.at < 0 || u.at < 0) continue;
            auto d=u.at-p, e=t.image-p;
            if (std::min(d,e)>best) {
                best=std::min(d,e); bp=p; bq=q; bd=d; bt=t.at-q; be=e;
            }
        }
    }
    assert(s[4]==0);
    std::cout<<"q "<<bq<<" p "<<bp<<" d(q) "<<bt<<" d(p) "<<bd
             <<" e4 "<<be<<" min "<<best<<"\n";
}
