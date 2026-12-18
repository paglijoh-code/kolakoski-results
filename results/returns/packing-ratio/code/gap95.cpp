#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <cstdint>
#include <cassert>
using namespace std;
using I=int64_t;using U=uint32_t;
struct Bound{I l,u,g;};
constexpr I scale=1000000000000000LL;
I down(I x){return (2*x)/3;}
I up(I x){return x>0?(2*x+2)/3:(2*x)/3;}
int main(int argc,char**argv){
 int k=atoi(argv[1]), top=atoi(argv[2]);I A=atoi(argv[3])*(scale/1000);
 assert(k>=2&&k<=24&&A<=10*scale);
 vector<array<U,2>> g(1);
 for(int i=0;i<k;i++){
   vector<array<U,2>> t(g.size()*2);
   for(U x=0;x<t.size();x++){U v=x&1,a=g[x>>1][v];t[x]={2*a+1-v,2*g[a][v]+1-v};}
   g.swap(t);
 }
 U N=1u<<k;
 vector<Bound> a(2*N),b(2*N);
 for(U i=0;i<2*N;i++)a[i]={scale*(i&1),A,A-scale*(i&1)};
 for(int j=1;j<=top;j++){
   U dead=0;I gap=-A;
   for(U p=0;p<N;p++){
    Bound one={A,0,-A},two=one;
    for(U z:{p,p+N}){
      auto c=a[z];U r=z&1;
      auto d=a[2*g[z>>1][r]+r];
      one.l=min(one.l,down(c.l));
      one.u=max(one.u,up(c.u));
      one.g=max(one.g,up(c.g));
      I l=max(scale,down(c.l+d.l)),u=min(A,up(c.u+d.u));
      two.l=min(two.l,l);
      two.u=max(two.u,u);
      two.g=max(two.g,min(u-l,up(c.g+d.g)));
    }
    b[2*p]=one;b[2*p+1]=two;
    dead+=two.g<0;gap=max(gap,two.g);
   }
   a.swap(b);
   if(j%20==0||dead==N) {printf("%d %u %ld\n",j,dead,gap);fflush(stdout);}
   if(dead==N)return 0;
 }
 return 1;
}
