// Fixed-time transfer from p ones and f free bits to a q-bit target.
// Builds on parity-columns-next: use both wings and a 5-bit permutation group.
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using Perm=array<uint8_t,32>;
struct Move{U x,g;};
U mul[256][256], bytepull[256][4][256];
U pull(U g,U w){
 auto p=bytepull[g];
 return p[0][w&255]|p[1][(w>>8)&255]|p[2][(w>>16)&255]|p[3][w>>24];
}
U rev(U x){
 x=__builtin_bswap32(x);
 x=((x>>4)&0x0f0f0f0f)|((x&0x0f0f0f0f)<<4);
 x=((x>>2)&0x33333333)|((x&0x33333333)<<2);
 return ((x>>1)&0x55555555)|((x&0x55555555)<<1);
}
U act(int a,U x,int k){
 if(!k)return 0;
 U b=x>>(k-1); x&=(1u<<(k-1))-1;
 while(a--)x=act(b+1,x,k-1);
 return ((1-b)<<(k-1))|x;
}
void init(){
 vector<Perm> g(3);
 for(U j=0;j<32;j++)g[0][j]=j,g[1][j]=act(1,j,5),g[2][j]=act(2,j,5);
 auto compose=[&](U i,U j){Perm z;for(U t=0;t<32;t++)z[t]=g[j][g[i][t]];return z;};
 for(U i=0;i<g.size();i++)for(U j:{1,2}){
  auto z=compose(i,j);if(find(g.begin(),g.end(),z)==g.end())g.push_back(z);
 }
 assert(g.size()==256);
 for(U i=0;i<256;i++)for(U j=0;j<256;j++){
  mul[i][j]=find(g.begin(),g.end(),compose(i,j))-g.begin();assert(mul[i][j]<256);
  for(U t=0;t<32;t++)if(j&(1u<<(g[i][t]%8)))bytepull[i][g[i][t]/8][j]|=1u<<t;
 }
}
using Step=array<Move,2>;
vector<int> wing(U b,int k){
 vector<int> w;
 while(k--){
  vector<int> next;int c=1+b;
  for(int x:w){next.insert(next.end(),x,c);c=3-c;}
  next.push_back(c);w.swap(next);
 }
 return w;
}
int main(int argc,char **argv){
 if(argc<6){cerr<<"p f q target width [one-sided]\n";return 1;}
 int p=atoi(argv[1]),f=atoi(argv[2]),q=atoi(argv[3]),t=atoi(argv[4]),l=atoi(argv[5]);
 bool both=argc==6;
 assert(p>0 && f>=5 && q>=5 && q<=l && l<=32 && f<=l && p+f>=l && q<31 && t>=0 && t<(1<<q));
 init();
 vector<Step> tab(1,Step{Move{0,1},Move{0,2}});
 vector<U> mask;
 for(int k=5;k<=l;k++){
  U n=1u<<(k-5);
  if(k==q){mask.assign(n,~0u);mask[t/32]^=1u<<(t%32);}
  if(k==l)break;
  if(k>=q){
   vector<U> next(2*n);
   for(U i=0;i<n;i++)for(U b=0;b<2;b++){
    auto r=tab[i][b];
    U w=mask[i]&pull(r.g,mask[r.x]);
    if(both&&w){
     auto a=tab[n-1-i][1-b];
     w&=rev(pull(a.g,rev(mask[n-1-a.x])));
    }
    next[b*n+i]=w;
   }
   mask.swap(next);
  }
  vector<Step> next(2*n);
  for(U i=0;i<n;i++)for(U b=0;b<2;b++){
   auto a=tab[i][b],d=tab[a.x][b];U high=(1-b)*n;
   next[b*n+i]=Step{Move{high+a.x,a.g},Move{high+d.x,mul[a.g][d.g]}};
  }
  tab.swap(next);
 }
 auto left=wing(0,p+f-l),right=wing(1,p+f-l);
 U n=tab.size(), count=1u<<(f-5);L bad=0,total=0;
 cout<<p<<" "<<f<<" "<<q<<" "<<t<<" "<<l<<" "<<left.size()<<" "<<right.size()<<" "<<both<<endl;
 for(U i=0;i<count;i++){
  U x=n-count+i,m=mask[x];Move a{x,0},b{n-1-x,0};
  for(U j=0;j<max(left.size(),right.size())&&m;j++){
   if(j<right.size()){
    auto s=tab[a.x][right[j]-1];a={s.x,mul[a.g][s.g]};
    m&=pull(a.g,mask[a.x]);total++;
   }
   if(both&&m&&j<left.size()){
    auto s=tab[b.x][left[j]-1];b={s.x,mul[b.g][s.g]};
    m&=rev(pull(b.g,rev(mask[n-1-b.x])));total++;
   }
  }
  if(m&&!bad)cout<<"witness "<<32ull*i+__builtin_ctz(m)<<endl;
  bad+=__builtin_popcount(m);
  if((i&((1u<<21)-1))==((1u<<21)-1))cerr<<i+1<<" "<<bad<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
 }
 cout<<"miss "<<bad<<" of "<<(1ull<<f)<<" extra lookups "<<total<<endl;
}
