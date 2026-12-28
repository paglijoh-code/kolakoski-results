// Independent check of a long branch. Expand the inner levels of A and
// B literally. The remaining outer layers have no marks. For them we
// tabulate both possible input letters at every choice of phases.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using std::string;
using I = std::int64_t;

char flip(char c) {return c=='1'?'2':'1';}
char colour(char d) {return d>'2'?d-2:d;}
string expand(const string& w,char c) {
    string s;
    s.reserve(2*w.size());
    for(char r:w){
        s.append(r-'0',c);
        c=flip(c);
    }
    return s;
}
string forced(const string& u) {
    string s=u.back()>'2'?"2":"";
    for(auto it=u.rbegin();it!=u.rend();++it){
        if(*it>'2')assert(s.front()=='2');
        s=expand(s+"1",colour(*it));
        if(*it>'2')s.erase(0,1);
    }
    return s;
}

struct Summary {
    I length=0, total=0, least=0;
    void add(const Summary& b){
        least=length?std::min(least,total+b.least):b.least;
        length+=b.length;
        total+=b.total;
    }
};
struct Entry { Summary t,v; int state=0; };
void print(Summary s){
    std::cout<<" length "<<s.length<<" signed gain "<<s.total<<" minimum "<<s.least<<"\n";
}

// A single letter drives the four lower expansions.
Entry base(int phases,char c) {
    Entry e;
    int h=c=='2'?1:-1;
    e.t={1,h,h};
    e.state=phases;
    string s(1,c);
    for(int j=0;j<4;++j){
        if(s.size()%2)e.state^=1<<j;
        s=expand(s,'1'+((phases>>j)&1));
    }
    for(char b:s){
        int y=b=='1'?1:-1;
        e.v.add({1,y,y});
    }
    return e;
}
std::vector<Entry> table(int outer) {
    std::vector<Entry> a(32);
    for(int p=0;p<16;++p)for(int c=0;c<2;++c)a[2*p+c]=base(p,'1'+c);
    for(int k=0;k<outer;++k){
        std::vector<Entry> b(2*a.size());
        for(int p=0;p<int(a.size());++p){
            int c=p%2;
            auto r=a[2*(p/2)+c];
            for(int i=0;i<2;++i){
                if(i){
                    auto& q=a[2*r.state+c];
                    r.t.add(q.t);r.v.add(q.v);r.state=q.state;
                }
                auto& e=b[2*p+i];
                e=r;
                e.state=2*r.state+1-c;
            }
        }
        a.swap(b);
    }
    return a;
}
int main(){
    constexpr int outer=17, k=46;
    const string s="22122112222221111221244422134421142123232424242122221112144423";
    assert(s.size()==62);
    string a=forced(s.substr(k));
    assert(a.size()>=402);
    a.resize(402);
    a+="111121212121";
    string b(512,'1');
    std::cout<<"depth "<<k<<" A "<<a.size()<<" B "<<b.size()<<"\n";
    for(int j=k-1;j>=outer;--j){
        char c=colour(s[j]);
        if(s[j]>'2')assert(a.front()=='2');
        assert(b.size()%2==0);
        b=expand(b,a.size()%2?flip(c):c);
        a=expand(a,c);
        if(s[j]>'2')a.erase(0,1);
    }
    int p=0;
    for(int j=0;j<outer;++j){
        assert(s[j]<='2');
        p=2*p+(s[j]-'1');
    }
    auto tab=table(outer);
    auto read=[&](const string& w){
        Entry total;
        for(char x:w){
            const auto& r=tab[2*p+x-'1'];
            total.t.add(r.t);total.v.add(r.v);p=r.state;
        }
        return total;
    };
    Entry prefix=read(a);
    int at=p;
    Entry cycle=read(b);
    assert(p==at);
    std::cout<<"prefix t";print(prefix.t);
    std::cout<<"prefix v";print(prefix.v);
    std::cout<<"cycle t";print(cycle.t);
    std::cout<<"cycle v";print(cycle.v);
    assert(prefix.t.least>0);
    // The unique early violation in v is at site 3. To test all later
    // sites, expand the first outer tile and rescan the rest of A.
    string first(1,a.front());
    for(int j=outer-1;j>=0;--j)first=expand(first,s[j]);
    for(int j=0;j<4;++j)first=expand(first,'1');
    assert(first.substr(0,5)=="12211");
    Summary tail;
    for(size_t i=3;i<first.size();++i){
        int y=first[i]=='1'?1:-1;
        tail.add({1,y,y});
    }
    p=0;
    for(int j=0;j<outer;++j)p=2*p+(s[j]-'1');
    p=tab[2*p+a.front()-'1'].state;
    for(size_t i=1;i<a.size();++i){
        const auto& r=tab[2*p+a[i]-'1'];
        tail.add(r.v);p=r.state;
    }
    assert(p==at && tail.length+3==prefix.v.length && tail.total==prefix.v.total+1);
    std::cout<<"prefix v after site 3";print(tail);
    assert(tail.least>0 && cycle.t.total>=0 && cycle.v.total>=0);
    assert(prefix.t.total+cycle.t.least>0 && prefix.v.total+cycle.v.least>=0);
}
