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
using B=uint64_t;
const int T=22;
vector<array<U,2>> G,Iv;
B step(B x,int b,int d){
 if(d<=T)return G[x&((1u<<d)-1)][b]&((1ull<<d)-1);
 int a=x&1;
 B v=step(x>>1,a,d-1);
 if(b)v=step(v,a,d-1);
 return 2*v+1-a;
}
B back(B x,int b,int d){
 if(d<=T)return Iv[x&((1u<<d)-1)][b]&((1ull<<d)-1);
 int a=1-(x&1);
 B v=back(x>>1,a,d-1);
 if(b)v=back(v,a,d-1);
 return 2*v+a;
}
int main(int argc,char**argv){
 int N=atoi(argv[1]); assert(N>=1&&N<=24);
 vector<array<U,2>> g(1);
 vector<Pair> a={{1,0},{1,1}};
 I p=1;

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

  if(n==N){
    int D=atoi(argv[2]),limit=atoi(argv[3]);
    assert(limit<35&&limit>N&&N>=6&&D<=400);
    U mod=b.size()-1;
    vector<unsigned char> seed(b.size());
    int blocked=0;
    for(U j=1;j<b.size();j+=2){
      seed[j]=100*b[j].l>D*b[j].u;
      blocked+=seed[j];
    }
    printf("k=%d threshold=%d/100 targets=%d\n",N,D,blocked);
    G.resize(1);
    for(int i=0;i<T;i++){
      vector<array<U,2>> f(G.size()*2);
      for(U x=0;x<f.size();x++){
        U r=x&1,t=G[x>>1][r];f[x]={2*t+1-r,2*G[t][r]+1-r};
      }
      f.swap(G);
    }
    Iv.resize(G.size());for(U j=0;j<G.size();j++)for(int r:{0,1})Iv[G[j][r]][r]=j;
    vector<B> v(b.size()/64);
    for(U j=0;j<b.size();j++)if(!seed[j])v[j>>6]|=1ull<<(j&63);
    for(int m=N+1;m<limit;m++){
      vector<B>w(v.size()*2);
      B cnt=0,all=0;
      for(B j=0;j<v.size();j++){
        for(B x=v[j];x;x&=x-1){
          B z=j*64+__builtin_ctzll(x),p=2*z;
          w[p>>6]|=1ull<<(p&63); ++all;
          if(!(z&3))continue;
          int r=z&1;
          for(int inv=0;inv<=1-r;inv++){
            B sib=2*(inv?back(z>>1,r,m-1):step(z>>1,r,m-1))+r;
            B parent=2*(inv?sib:z)+1;
            if(!seed[parent&mod]&&((v[sib>>6]>>(sib&63))&1)){
              w[parent>>6]|=1ull<<(parent&63); ++cnt;
            }
          }
        }
      }
      printf("h=%d unary=%lu double=%lu\n",m-N,all,cnt);fflush(stdout);
      if(!cnt)return 0;
      v.swap(w);
    }
    return 1;
  }
  a.swap(b);
  vector<array<U,2>> h(g.size()*2);
  for(U j=0;j<h.size();j++){U i=j&1,t=g[j>>1][i];h[j]={2*t+1-i,2*g[t][i]+1-i};}
  h.swap(g);
 }
}
