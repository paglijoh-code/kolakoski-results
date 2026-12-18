#include <cstdint>
#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
using namespace std;
using B=uint64_t; using U=uint32_t;
struct Cell{B u,l;U dest,len;};
int main(){
 vector<array<Cell,2>> tab(1);
 B p=1;tab[0][0]={1,0,0,1};tab[0][1]={1,1,0,1};
 puts("k s100 count mass_numerator denominator");
 for(int h=1;h<=21;h++){
   p*=3;
   vector<array<Cell,2>> t(tab.size()*2);
   for(U z=0;z<t.size();z++){
     U v=z&1;
     auto x=tab[z>>1][v],y=tab[x.dest][v];
     t[z][0]={2*x.u,2*x.l,2*x.dest+1-v,x.len};
     t[z][1]={min(p,2*(x.u+y.u)),max(p,2*(x.l+y.l)),2*y.dest+1-v,x.len+y.len};
   }
   if(h>=14){
    // Height h lengths give stationary mass to prefixes with h typed bits.
    // Use the previous table for the obstacle at height h-1.
    B total=0;
    for(U z=0;z<tab.size();z++)for(int i:{0,1}){
      assert(t[z][i].len==t[z+tab.size()][i].len);
      total+=t[z][i].len;
    }
    assert(total==p);
    for(B s:{301,321,331,341,351,355}){
     B num=0,cnt=0;
     for(U z=0;z<tab.size();z++){
        auto a=tab[z][1];
        if(100*a.l>=s*a.u){num+=t[z][1].len;cnt++;}
     }
     if(num)printf("%d %lu %lu %lu %lu\n",h-1,s,cnt,num,p);
    }
   }
   tab.swap(t);
 }
}
