// The quotients of Section 8: E G(V_j,b)^2 / E xi^2 under Q_R, b = a+L, R = j+b+1, for 0 <= j <= 14, b >= 12.
// Usage: split_ratio LIMIT           directly on the first LIMIT letters of K (10^6 to 1.2*10^10; memory LIMIT/4 bytes)
//        split_ratio LIMIT CUTS      with the lengths from the file CUTS, the output of "jumps A B 26": R <= 27+A
// Output (CSV): L, j, b, R, G = E G^2, X = E xi^2, tau = G/X, weighted = E pi(1-pi)G^2 / X. The quotients are of two averages;
// vertices with one child count 0 in G and stay in X. Floating point (long double); lengths and counts are integers.
// K is packed, one bit per letter, with ranks. Positions are zero-based cuts, the root is [1,2).
#undef NDEBUG
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint64_t;
using D=long double;
using namespace std;
vector<U> bits,base;
int two(U i){return (bits[i/64]>>(i%64))&1;}
U rank2(U i){return base[i/64]+__builtin_popcountll(bits[i/64]&((U(1)<<(i%64))-1));}
U P(U i){return i+rank2(i);}
struct Level{
 vector<U> cut;
 vector<int> child;
 vector<vector<U>> weight;
 int size()const{return int(cut.size())-1;}
} z[40];

int main(int argc,char**argv){
 U limit=argc>=2?strtoull(argv[1],nullptr,10):1000000000;
 if(limit<1000000||limit>12000000000ULL)return 2;
 bits.resize(limit/64+3);base.resize(bits.size());
 bits[0]=6;
 for(U i=2,k=3;k<limit;++i){
  int len=1+two(i);
  if(i&1){bits[k/64]|=U(1)<<(k%64); if(len==2)bits[(k+1)/64]|=U(1)<<((k+1)%64);}
  k+=len;
 }
 for(U i=1;i<base.size();++i)base[i]=base[i-1]+__builtin_popcountll(bits[i-1]);
 const char* check="1221121221221121122121121221121121221221121221";
 for(int i=0;check[i];++i)assert(two(i)==check[i]-'1');
 vector<U> ends={2};
 while(P(ends.back())<=limit)ends.push_back(P(ends.back()));
 vector<vector<U>> cuts; // cuts[i][x] = P^i(x), 0 <= x <= P^27(2)
 int most=0;             // largest i in cuts
 if(argc==3){
  FILE* input=fopen(argv[2],"r"); assert(input);
  int i,x; unsigned long long y;
  while(fscanf(input,"%d%d%llu",&i,&x,&y)==3){
   if(i==(int)cuts.size())cuts.push_back({});
   assert(i==(int)cuts.size()-1 && x==(int)cuts[i].size());
   cuts[i].push_back(y);
  }
  fclose(input);
  assert(ends.size()>27 && cuts.size()>1);
  most=int(cuts.size())-1;
  for(auto &a:cuts)assert(a.size()==ends[27]+1);
  for(int i=0;i<=most;i++)for(U u=0;u<cuts[i].size();u++){
   auto y=cuts[i][u];
   if(i==0)assert(y==u);
   else if(cuts[i-1][u]<=limit)assert(y==P(cuts[i-1][u]));
   if(u)assert(y>cuts[i][u-1]);
  }
  ends.resize(28+most);
  for(int j=28;j<=27+most;j++)ends[j]=cuts[j-27][ends[27]];
 }
 int maxR=int(ends.size())-1-(argc==3);
 fprintf(stderr,"rows=0..%d final_length=%llu cap=%llu\n",maxR,(unsigned long long)ends[maxR]-1,(unsigned long long)limit);
 int top=min(27,maxR);
 z[0].cut={1,2};
 for(int d=0;d<top;d++){
  auto &a=z[d],&b=z[d+1]; b.cut.push_back(1);
  for(int i=0;i<a.size();++i){
   a.child.push_back(b.size());
   U p=P(a.cut[i]),q=P(a.cut[i+1]);assert(p==b.cut.back());
   if(q-p==3)b.cut.push_back(p+(two(p)?1:2));
   else if(q-p==2 && two(p)&&two(p+1))b.cut.push_back(p+1);
   else assert(q-p==2);
   b.cut.push_back(q);
  }
  a.child.push_back(b.size());
 }
 for(int d=0;d<=top;d++){
  auto &a=z[d];vector<U> u=a.cut;
  a.weight.resize(maxR+2);
  for(int r=d;r<=maxR+(argc==3);r++){
   if(argc==3)for(int i=0;i<=a.size();i++){
    int steps=r-d;
    U s=a.cut[i];
    for(;steps>most;--steps)s=P(s); // up to level 27 at most
    assert(s<cuts[steps].size());
    u[i]=cuts[steps][s];
   }
   assert(u[0]==1 && u.back()==ends[r]);
   auto &l=a.weight[r];l.resize(a.size());
   for(int i=0;i<a.size();++i)l[i]=u[i+1]-u[i];
   if(argc!=3 && r<maxR)for(auto &p:u)p=P(p);
  }
 }
 printf("L,j,b,R,G,X,tau,weighted\n");
 for(int L:{6,8,10,12})for(int j=0;j<=14;j++){
  int k=j+1+L;
  for(int R=j+13;R<=maxR;R++){
   auto &w=z[k].weight[R];vector<D> mu(w.size()),mass(w.size()),sq(w.size());
   U p=1;
   for(int i=0;i<(int)w.size();++i){
    U q=p+w[i];mass[i]=w[i];U count=argc==3?z[k].weight[R+1][i]-w[i]:rank2(q)-rank2(p);
    assert(count<=w[i]);
    mu[i]=D(int64_t(2*count)-int64_t(w[i]))/mass[i];p=q;
   }
   vector<D> leaf=mu; D err=0;
   D G=0,X=0,W=0;
   // Weighted variance decomposition. The numerator uses only the first split.
   for(int d=k-1;d>=j;--d){
    auto &ch=z[d].child;
    for(int i=0;i<z[d].size();++i){
     int u=ch[i],v=ch[i+1]-1;
     D l=mass[u],r=u==v?0:mass[v],diff=mu[u]-mu[v];
     if(d==j){G+=(l+r)*diff*diff;W+=l*r/(l+r)*diff*diff;}
     sq[i]=sq[u]+(u==v?0:sq[v])+l*r/(l+r)*diff*diff;
     mu[i]=(l*mu[u]+r*mu[v])/(l+r);mass[i]=l+r;
     assert(mass[i]==z[d].weight[R][i]);
    }
   }
   for(int i=0;i<z[j].size();++i){
    int start=i,stop=i+1;
    for(int d=j;d<k;++d){start=z[d].child[start];stop=z[d].child[stop];}
    D direct=0;
    for(int u=start;u<stop;u++){D delta=leaf[u]-mu[i];direct+=w[u]*delta*delta;}
    err=max(err,fabsl(direct-sq[i])/max(D(1),direct));X+=sq[i];
   }
   assert(err<1e-10L);
   assert(X>0 && p==ends[R]);
   printf("%d,%d,%d,%d,%.16Lg,%.16Lg,%.16Lg,%.16Lg\n",L,j,R-j-1,R,G/(p-1),X/(p-1),G/X,W/X);
  }
 }
}
