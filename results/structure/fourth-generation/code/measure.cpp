// Verify both walks along a long forced prefix. The first 20 pairs
// have no marks. Everything deeper is expanded literally.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using std::string;
using I = std::int64_t;
using Byte = std::int16_t;

string expand(const string& w,char c) {
    string z;
    z.reserve(w.size()*2);
    for(char a:w){
        z+=c;
        if(a=='2')z+=c;
        c='1'+'2'-c;
    }
    return z;
}
string forced(const string& s){
    string w=s.back()>'2'?"2":"";
    for(auto i=s.rbegin();i!=s.rend();++i){
        bool mark=*i>'2';
        assert(!mark||(!w.empty()&&w.front()=='2'));
        w+='1';
        w=expand(w,mark?*i-2:*i);
        if(mark)w.erase(0,1);
    }
    return w;
}

// These small types store individual table entries only. Check every
// narrowing conversion, even at phases never used along the branch.
struct Piece {
    int n;
    Byte h,m;
};
Piece join(Piece a,Piece b){
    int h=a.h+b.h, m=std::min<int>(a.m,a.h+b.m);
    assert(h==Byte(h)&&m==Byte(m));
    return {a.n+b.n,Byte(h),Byte(m)};
}
struct Total {
    I n=0,h=0,m=0;
    void add(Piece a){
        m=n?std::min(m,h+a.m):a.m;
        n+=a.n;h+=a.h;
    }
    void print()const{
        std::cout<<n<<" "<<h<<" "<<m<<"\n";
        assert(m>0);
    }
};
struct Tile {Piece x,y;int next;};
Tile lower(int p,int a){
    string w(1,char('1'+a));
    int next=p;
    for(int j=0;j<4;++j){
        if(w.size()%2)next^=1<<j;
        w=expand(w,'1'+((p>>j)&1));
    }
    Byte dx=a?1:-1;
    Piece q{0,0,0};
    for(char c:w){
        Byte dy=c=='1'?1:-1;
        Piece e{1,dy,dy};
        q=q.n?join(q,e):e;
    }
    return {{1,dx,dx},q,next};
}

int main(){
    constexpr int r=20;
    const string s="22122112222221111221244422134421142123232424242122221112144423232214";
    assert(s.size()==68);
    int p=0;
    for(int i=0;i<r;++i){
        assert(s[i]=='1'||s[i]=='2');
        p=2*p+(s[i]-'1');
    }
    string w=forced(s.substr(r));
    std::cout<<"instructions "<<s<<" inner "<<w.size()<<std::endl;
    // A table for j expansions followed by the four lower ones.
    // Low bit = next colour at the innermost expansion.
    std::vector<std::vector<Tile>> t(r+1);
    for(int i=0;i<32;++i)t[0].push_back(lower(i/2,i%2));
    for(int j=1;j<=r;++j){
        const auto& prev=t[j-1];
        auto& row=t[j];
        row.reserve(2*prev.size());
        for(int i=0;i<int(prev.size());++i){
            int c=i%2;
            auto a=prev[i], b=prev[2*a.next+c];
            row.push_back({a.x,a.y,2*a.next+1-c});
            row.push_back({join(a.x,b.x),join(a.y,b.y),2*b.next+1-c});
        }
    }
    // Handle the exceptional first three positions of v directly.
    Total x,y;
    auto head=t[r][2*p+w.front()-'1'];
    x.add(head.x);
    string h(1,w.front());
    for(int j=r-1;j>=0;--j)h=expand(h,s[j]);
    for(int j=0;j<4;++j)h=expand(h,'1');
    assert(h.substr(0,5)=="12211");
    for(size_t i=3;i<h.size();++i){
        Byte dy=h[i]=='1'?1:-1;
        y.add({1,dy,dy});
    }
    assert(y.n+3==head.y.n && y.h==head.y.h+1);
    p=head.next;
    for(size_t i=1;i<w.size();++i){
        const auto& a=t[r][2*p+w[i]-'1'];
        x.add(a.x);y.add(a.y);p=a.next;
    }
    // Supply the provisional length 1 in each of the remaining rows.
    for(int j=r;j>0;--j){
        const auto& a=t[j][2*p];
        x.add(a.x);y.add(a.y);p=a.next/2;
    }
    std::cout<<"top ";x.print();
    std::cout<<"lower after 3 ";y.print();
}
