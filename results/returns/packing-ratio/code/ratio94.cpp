#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
using I=int64_t;using U=uint32_t;
struct Pair{I u,l;};
bool lessr(Pair x,Pair y){return (__int128)x.l*y.u<(__int128)x.u*y.l;}
int main(int argc,char**argv){
 int N=atoi(argv[1]); assert(N>=1&&N<=24);
 vector<array<U,2>> g(1);
 vector<Pair> a={{1,0},{1,1}};
 I p=1;
 puts("n min_num min_den argmin max_num max_den argmax K_num K_den under_2 under_3 min max K");
 for(int n=1;n<=N;n++){
  p*=3;
  vector<Pair>b(a.size()*2);
  U lo=1,hi=1,h2=0,h3=0;
  for(U z=0;z<a.size();z++){
   auto x=a[z],y=a[2*g[z>>1][z&1]+(z&1)];
   b[2*z]={2*x.u,2*x.l};
   U j=2*z+1;
   auto &r=b[j];
   r={min(p,2*(x.u+y.u)),max(p,2*(x.l+y.l))};
   if(lessr(r,b[lo]))lo=j;
   if(lessr(b[hi],r))hi=j;
   h2+=r.l<=2*r.u;h3+=r.l<=3*r.u;
   assert(!lessr(r,a[j&(a.size()-1)]));
  }
  auto x=b[lo],y=b[hi],z=b.back();
  printf("%d %ld %ld %u %ld %ld %u %ld %ld %u %u %.9f %.9f %.9f\n",n,x.l,x.u,lo,y.l,y.u,hi,z.l,z.u,h2,h3,1.*x.l/x.u,1.*y.l/y.u,1.*z.l/z.u);
  if(n==N)break;
  a.swap(b);
  vector<array<U,2>> h(g.size()*2);
  for(U j=0;j<h.size();j++){U i=j&1,t=g[j>>1][i];h[j]={2*t+1-i,2*g[t][i]+1-i};}
  h.swap(g);
 }
}
