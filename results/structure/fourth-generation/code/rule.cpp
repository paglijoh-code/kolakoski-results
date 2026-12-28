// Exhaust a class of extension rules for the two prefix inequalities.
// Digits 1,2 mean the two colours. Digits 3,4 carry the same colours
// with a deletion. An initial segment and one period use <=20 pairs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#ifdef DEEP_RULE
using Word = __uint128_t;
#else
using Word = std::uint64_t;
#endif
using Height = std::int64_t;
using std::string;

// Prefix minima include the empty prefix. y is minus the height in v.
struct Walk {
    Height x = 0, y = 0, minx = 0, miny = 0;
    void append(const Walk& q) {
        minx = std::min(minx, x + q.minx);
        miny = std::min(miny, y + q.miny);
        x += q.x;
        y += q.y;
    }
};
struct Action {
    Word out = ~Word(0);
    Walk walk;
};

// Lowest four bits are ordinary phases for E_1^4. Each higher bit is
// the colour of the last, provisionally single, run at one further
// level. 0 means colour 1 and 1 means colour 2.
Action bottom(Word phases, int a) {
    assert(phases < 16);
    Action r;
    r.out = phases;
    string w(1, char(a));
    for (int j = 3; j >= 0; --j) {
        Word bit = Word(1) << j;
        string z;
        for (int count : w) {
            z.append(count, char(1 + bool(r.out & bit)));
            r.out ^= bit;
        }
        w.swap(z);
    }
    r.walk.x = 2*a - 3;
    r.walk.minx = std::min<Height>(0, r.walk.x);
    for (int c : w) {
        r.walk.y += 3 - 2*c;
        r.walk.miny = std::min(r.walk.miny, r.walk.y);
    }
    return r;
}

// Given the actual length a of a provisional run of colour b, append
// b^(a-1) followed by the first letter of the next run of colour 3-b.
// Only this increment passes through the remaining levels.
#ifdef DEEP_RULE
constexpr int cache_depth = 19;
#else
constexpr int cache_depth = 16;
#endif
std::array<std::vector<Action>, cache_depth+1> memo;
Action advance(int k, Word phases, int a) {
    Action* slot = nullptr;
    if (k <= cache_depth) {
        slot = &memo[k][2*phases + (a-1)];
        if (slot->out != ~Word(0)) return *slot;
    }
    Action r;
    if (!k) {
        r = bottom(phases, a);
    } else {
        Word bit = Word(1) << (k+3);
        int b = 1 + bool(phases & bit);
        r.out = phases & (bit-1);
        auto feed = [&](int c) {
            auto q = advance(k-1, r.out, c);
            r.walk.append(q.walk);
            r.out = q.out;
        };
        if (a == 2) feed(b);
        feed(3-b);
        if (b == 1) r.out |= bit;
    }
    if (slot) *slot = r;
    return r;
}

struct State {
    Word phases;
    Height x, y;
    bool marked;
    // Fill in one more pair at depth k+1, retaining only necessary
    // conditions. A true return need not mean the string survives.
    bool extend(int k, char digit) {
        int c = 1 + (digit-'1')%2;
        bool cut = digit > '2';
        if (marked && c != 2) return false;
        auto feed = [&](int a) {
            auto r = advance(k, phases, a);
            phases = r.out;
            bool legal = x+r.walk.minx > 0 && y+r.walk.miny >= 0;
            x += r.walk.x;
            y += r.walk.y;
            return legal;
        };
        // New forced input to the old tower is c or c(3-c). A mark
        // at depth k means we already supplied its first letter, 2.
        if (!marked && !feed(c)) return false;
        if (cut && !feed(3-c)) return false;
        if ((cut ? 3-c : c) == 2) phases |= Word(1) << (k+4);
        marked = cut;
        return true;
    }
};

struct Seed {string s; State z;};
// For every certified zero-mark seed at depths 20 through 26, allow
// arbitrary marks in the period starting immediately after that seed.
void tails(int pmax, State start) {
    std::ifstream in("certificates/loops.txt");
    int seeds=0;
    int last[20]={},count[20]={};
    string s,a,b;
    int x,y;
    while(in>>s>>a>>b>>x>>y) {
        if (s.size()<20) continue;
        ++seeds;
        State z=start;
        for (int i=1;i<int(s.size());++i) assert(z.extend(i,s[i]));
        std::vector<Seed> level{{"",z}};
        for (int p=1;p<=pmax;++p) {
            std::vector<Seed> next;
            for (const auto& node:level) for (char d='1';d<='4';++d) {
                auto r=node.z;
                if (!r.extend(int(s.size())+p-1,d)) continue;
                string block=node.s+d;
                next.push_back({block,r});
                if (r.marked && (block.front()-'1')%2==0) continue;
                ++count[p];
                int n=int(s.size())+p;
                while (n<60 && r.extend(n,block[(n-s.size())%p])) ++n;
                assert(n<60);
                last[p]=std::max(n+1,last[p]);
            }
            level.swap(next);
        }
    }
    assert(in.eof() && seeds==75);
    std::cout<<"zero-mark seeds "<<seeds<<" depths 20 to 26\n";
    for (int p=1;p<=pmax;++p) std::cout<<p<<" "<<count[p]<<" "<<last[p]<<std::endl;
}

int main() {
    for (int k=0; k<=cache_depth; ++k) memo[k].resize(Word(32)<<k);
    // Positivity forces 22, so the first pair must be unmarked 2.
    // At depth one only that first 2 is forced. Its fourfold image
    // 12211 ends at -1 and is nonpositive from site 4 on.
    auto initial = bottom(0, 2);
    assert(initial.walk.y == 1);
    State start{16 | initial.out, 1, 1, false};
#ifdef DEEP_RULE
    // Optional discovery run, separate from the direct score check.
    // Try every two-pair extension in lexicographic order. A tie keeps
    // the first pair of digits seen. Failure here is local to this path.
    string s = "22122112222221111221";
    for (int j=1; j<int(s.size()); ++j) assert(start.extend(j,s[j]));
    while (s.size()<68) {
        Word best=0;
        Seed choice;
        int k=int(s.size());
        for (char a='1';a<='4';++a) for (char b='1';b<='4';++b) {
            State q=start;
            if (!q.extend(k,a) || !q.extend(k+1,b)) continue;
            Word value=Word(q.x)*Word(1+q.y);
            if (value>best) {
                best=value;
                choice={s+a+b,q};
            }
        }
        if (!best) {
            std::cout<<"No passing block from "<<s<<std::endl;
            break;
        }
        s=choice.s;
        start=choice.z;
        std::cout<<s.size()<<" "<<s<<" "<<start.x<<" "<<1+start.y<<std::endl;
    }
    return 0;
#else
    std::vector<Seed> live{{"2", start}};
    constexpr int length = 20, limit = 56;
    for (int k=1; k<length; ++k) {
        std::vector<Seed> next;
        for (const auto& seed : live) {
            for (char d='1'; d<='4'; ++d) {
                State z = seed.z;
                if (z.extend(k, d)) next.push_back({seed.s+d, z});
            }
        }
        live.swap(next);
        std::cout << k+1 << " prefixes " << live.size() << std::endl;
    }
    // A period p with preperiod <=20-p repeats the last p digits.
    std::cout << "period legal-seeds last-failure multiplicity\n";
    for (int p=1; p<=length; ++p) {
        int count=0, last=0, times=0;
        for (const auto& seed : live) {
            auto z = seed.z;
            if (z.marked && (seed.s[length-p]-'1')%2==0) continue;
            ++count;
            int k=length;
            while (k<limit && z.extend(k, seed.s[length-p+(k-length)%p])) ++k;
            assert(k < limit);
            if (k+1>last) { last=k+1; times=0; }
            if (k+1==last) ++times;
            if (k+1==limit) std::cout << "last seed " << seed.s << std::endl;
        }
        std::cout << p << " " << count << " " << last << " " << times << std::endl;
    }
    tails(6, start);
#endif
}
