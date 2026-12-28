// A right-infinite smooth-row example. The seed 12 extends to K.
// A block summary is (length, final excess, least nonempty prefix excess).
// Cache expansion through k active rows by symbol and next run phases.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using I=std::int64_t;
struct Summary { I length=0, end=0, low=0; };
void append(Summary& a, const Summary& b) {
    if(!b.length) return;
    a.low=a.length?std::min(a.low,a.end+b.low):b.low;
    a.end+=b.end;
    a.length+=b.length;
}
std::string expand(const std::string& w, char c) {
    std::string out;
    for(char r:w) {
        out.append(r-'0',c);
        c='1'+'2'-c;
    }
    return out;
}
struct Entry { Summary top, bottom; int next=0; };
int main(int argc,char** argv) {
    int k=argc>1 ? std::stoi(argv[1]) : 15;
    if(k<12 || k>16) return 1;
    const std::string u="2212211222222111122112222121122212212211112222221";
    assert(u.size()==49);
    std::string inner="12";
    for(int i=int(u.size())-1;i>=k;--i)inner=expand(inner,u[i]);
    std::vector<Entry> table(2<<(k+4));
    int state=0;
    // Bit 0 is the innermost next run. Four outer bits start at 0.
    for(int i=0;i<k;++i)state=2*state+(u[i]-'1');
    Summary top,bottom;
    bool first=true;
    for(char x:inner) {
        Entry& e=table[2*state+x-'1'];
        if(!e.top.length) {
            int next=state;
            std::string part(1,x);
            for(int bit=0;bit<k+4;bit++) {
                char c='1'+((state>>bit)&1);
                if(part.size()%2)next ^= 1<<bit;
                part=expand(part,c);
                if(bit+1==k)for(char a:part) {
                    int sign=a=='2'?1:-1;
                    append(e.top,{1,sign,sign});
                }
            }
            for(char a:part) {
                int sign=a=='1'?1:-1;
                append(e.bottom,{1,sign,sign});
            }
            e.next=next;
            if(first) {
                assert(part.substr(0,5)=="12211");
                for(std::size_t i=3;i<part.size();++i) {
                    int sign=part[i]=='1'?1:-1;
                    append(bottom,{1,sign,sign});
                }
            }
        }
        append(top,e.top);
        if(!first)append(bottom,e.bottom);
        state=e.next;
        first=false;
    }
    for(auto r:{top,bottom})
        std::cout<<"length "<<r.length<<" excess "<<r.end<<" minimum "<<r.low<<'\n';
    assert(top.low>0 && bottom.low>0);
}
