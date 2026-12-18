#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <cstdint>
#include <cassert>
using namespace std;
using U=uint32_t;using B=uint64_t;
struct Bound{U l,u;};
constexpr U scale=10000000;
int main(int argc,char**argv){
 int k=atoi(argv[1]), top=atoi(argv[2]);U A=atoi(argv[3])*10000;
 assert(k>=2&&k<=24&&A<=10*scale);
 vector<array<U,2>> g(1);
 for(int i=0;i<k;i++){
   vector<array<U,2>> t(g.size()*2);
   for(U x=0;x<t.size();x++){U v=x&1,a=g[x>>1][v];t[x]={2*a+1-v,2*g[a][v]+1-v};}
   g.swap(t);
 }
 U N=1u<<k;
 vector<Bound> a(2*N);
 for(U i=0;i<2*N;i++)a[i]={scale*(i&1),A};
 for(int j=1;j<=top;j++){
    vector<Bound> b(a.size());
    U dead=0,change=0;
    for(U p=0;p<2*N;p++){
     auto [l,u]=a[p];
     U L=A+1,H=0;
     if(l<=u)for(U z=p>>1;z<2*N;z+=N){
       auto c=a[z];if(c.l>c.u)continue;
       if(p&1){
         int r=z&1;
         auto d=a[2*g[z>>1][r]+r];
         if(d.l>d.u)continue;
         c.l+=d.l;c.u+=d.u;
       }
       U x=2*c.l/3,y=(2*c.u+2)/3;
       if(x<=y){L=min(L,x);H=max(H,y);}
     }
     L=max(l,L);H=min(u,H);if(L>H){L=A+1;H=0;}b[p]={L,H};dead+=(p&1)&&(L>H);
     change+=l!=L||u!=H;
    }
    a.swap(b);
    if(j>=k-1&&(j<=k+7||j%10==0||dead==N||!change))printf("%d %u %u\n",j,dead,change);
    if(!change||dead==N)break;
 }
}
