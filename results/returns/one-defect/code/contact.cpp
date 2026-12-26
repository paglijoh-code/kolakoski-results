// c++ -O3 -std=c++17 contact.cpp -o contact && ./contact
#include <algorithm>
#include <bitset>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int H=290;
using B=bitset<H+1>;
struct Cell { B f[8]; int inactive=0; };
const int maxg[8]={5,80,80,149,80,149,149,219};
string k="122";
vector<int> p{0};
bool singleton(int a){ return k[a-1]!=k[a+1]; }
int table(int a){
    if(!k.compare(a,4,"1221") || !k.compare(a,4,a%2?"1122":"2211")) return 4;
    if(a%2 && !k.compare(a,5,"11211")) return 5;
    return 0;
}
// depth -1 uses an absolute cutoff. Otherwise read only the next layer.
using Layer=vector<Cell>;
Layer scan(int L,int N,int depth){
    assert(6<=L && L<=N && N<int(k.size()));
    int offset=depth<0?L:p[L]+1;
    Layer next;
    if(depth>0) next=scan(offset,p[N]-1,depth-1);
    Layer s(N-L+1);
    const Layer &child=depth<0?s:next;
    Cell positive[223];
    for(int a=N;a>=L;--a){
        auto &row=s[a-L];
        int base=table(a), x=p[a]+1;
        for(int g=1;g<=min(219,N-a);g++){
            int b=a+g,y=p[b]-1,h=y-x;
            bool stop=depth==0 || (depth<0 && y>N);
            int opts=0;
            if(g<=3) opts=1<<4;
            else if(stop) opts=254;
            else if(h<=H){
                assert(h>0);
                for(int i=1;i<8;i++) if(child.at(x-offset).f[i][h]) opts|=1<<i;
                if(h==8 && child.at(x-offset).inactive==4 && child.at(x+4-offset).inactive==4){
                    if(x%2==0 && !k.compare(x,8,"12212211")) opts|=1<<1;
                    if(x%2==1 && !k.compare(x,8,"11221221")) opts|=1<<2;
                }
            }
            if(g==base && (stop || child.at(x-offset).inactive==h)){
                opts|=1;
                row.inactive=g;
            }
            if(!opts) continue;
            for(int i=0;i<8;i++) if((opts&(1<<i)) && g<=maxg[i]){
                row.f[i].set(g);
                if(b>=N) continue;
                bool one=singleton(b);
                for(int j=0;j<8;j++) if(!(i&j)){
                    row.f[i|j]|=positive[b%223].f[j]<<g;
                    if(one) row.f[i|j]|=s[b+1-L].f[j]<<(g+1);
                }
            }
        }
        positive[a%223]=row;
        row.f[4].set(0);
        if(a<N && singleton(a))
            for(int j=0;j<4;j++) row.f[4|j]|=s[a+1-L].f[j]<<1;
    }
    return s;
}
int options(const Cell &c,int h){
    int m=0;
    for(int j=0;j<8;j++) if(c.f[j][h]) m|=1<<j;
    return m;
}
int main(){
    for(int i=2;i<5500000;i++) k.append(k.at(i)-'0',char('1'+i%2));
    for(char c:k) p.push_back(p.back()+c-'0');
    vector<pair<int,int>> refine;
    {
        auto all=scan(6,524288,-1);
        for(int a=6;a<=878;a++) for(int d=0;d<=1;d++){
            int b=a+d,h=p[a]-1-b;
            if((d && !singleton(a)) || h<1 || h>H) continue;
            int m=options(all[b-6],h);
            if(!m) continue;
            cout<<"["<<a<<","<<b<<"] options "<<m;
            int x=b,y=p[a]-1;
            while(x<y && y-x<=4){
                x=p.at(x)+1;
                y=p.at(y)-1;
            }
            if(x>=y) cout<<" contact "<<x<<" "<<y;
            else refine.emplace_back(b,p[a]-1);
            cout<<endl;
        }
    }
    for(auto [l,r]:refine){
        auto layer=scan(l,r,32);
        cout<<"strip "<<l<<" "<<r<<" options "<<options(layer[0],r-l)<<endl;
    }
}
