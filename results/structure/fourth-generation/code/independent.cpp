// Separate check: all 4096 words, only three rounds of exclusions,
// full expansions retaining *all* offsets, then project endpoints by
// counting run boundaries at each stage. Both final colors are used.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using Word = std::string;
bool allowed(Word w) {
    for(int level=0;level<3;++level) {
        Word next;
        for(unsigned i=0;i<w.size();) {
            unsigned k=i+1;
            while(k<w.size() && w[k]==w[i]) ++k;
            if(k-i>2) return false;
            if(k-i==2 || (i && k<w.size())) next.push_back(char('0'+k-i));
            i=k;
        }
        w=next;
    }
    return true;
}
struct Expansion {
    Word v;
    std::vector<int> ends;
    Expansion(Word w, int phase) {
        for(unsigned i=0;i<=w.size();++i)ends.push_back(i);
        for(int bit=3;bit>=0;--bit) {
            std::vector<int> runs{0};
            v.clear();
            int color=(phase>>bit)&1;
            for(char a:w) {
                v.append(a-'0',char('1'+color));
                color=1-color;
                runs.push_back(int(v.size()));
            }
            for(auto& end:ends) end=runs[end];
            w=v;
        }
    }
};
int endpoint(const Word& u,int start) {
    int ones=0;
    for(int i=start;i<int(u.size());++i) {
        ones+=u[i]=='1';
        if(2*ones==i+1-start) return i+1;
    }
    return -1;
}
int lift(const Expansion& t,int i) {return i<0 ? -1 : t.ends.at(i);}
int earliest(std::initializer_list<int> stops,int start) {
    int n=1000000;
    for(int r:stops) if(r>=0) n=std::min(n,r-start);
    return n;
}
int main() {
    int words=0, count=0, maxpair=0, maxchain=0, continued=0;
    for(int mask=0;mask<4096;++mask) {
        Word w;
        for(int b=0;b<12;++b)w.push_back(char('1'+((mask>>b)&1)));
        if(!allowed(w))continue;
        ++words;
        int e0=endpoint(w,0);
        for(int c=0;c<16;c++) {
            Expansion a(w,c);
            assert(a.ends[1]<=9);
            for(int i=0;i<a.ends[1];++i) {
                ++count;
                int e1=endpoint(a.v,i), e01=lift(a,e0);
                if(c>=2 || w[0]!='2' || i!=3)
                    maxpair=std::max(maxpair,earliest({e01,e1},i));
                // For a hypothetical score above 894 the final two steps
                // are forced. Do not prune using known early endpoints.
                if(a.v[i]!='2')continue;
                Word v=a.v.substr(i);
                Expansion b(v,1);
                assert(b.ends[1]>3 && b.v[3]=='2');
                int e2=endpoint(b.v,3);
                int e02=lift(b,e01<0?-1:e01-i), e12=lift(b,e1<0?-1:e1-i);
                for(int z=0;z<2;z++) {
                    Expansion d(b.v.substr(3),z);
                    assert(d.ends[1]>3);
                    auto project=[&](int k){return k<0?-1:lift(d,k-3);};
                    maxchain=std::max(maxchain,earliest({project(e02),project(e12),
                                             project(e2),endpoint(d.v,3)},3));
                    ++continued;
                }
            }
        }
    }
    std::cout<<"words "<<words<<" cases "<<count<<" extended "<<continued
             <<" pair "<<maxpair<<" chain "<<maxchain<<'\n';
    assert(words==80 && maxpair==54 && maxchain==894);
}
