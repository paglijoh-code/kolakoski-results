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
// Begin at the LEFT edge of the entire common context.
// All low suffix bits are carried forward at once. top=5+number of high bits.
// A 6-bit action is encoded by a swap and two actions on 5 bits.
U combine(U a,U b){
 U s=(a^b)&1;
 for(U i=0;i<2;i++)s|=mul[(a>>(1+8*i))&255][(b>>(1+8*(i^(a&1))))&255]<<(1+8*i);
 return s;
}
U inverse5[256];
U inv(U g){
 U a=inverse5[(g>>1)&255],b=inverse5[g>>9];
 return g&1?1+(b<<1)+(a<<9):(a<<1)+(b<<9);
}
L fetch(U g,L x){
 U a=x,b=x>>32;
 if(g&1)swap(a,b);
 return pull((g>>1)&255,a)|(L(pull(g>>9,b))<<32);
}
L reverse64(L x){return rev(x>>32)|(L(rev(x))<<32);}
struct Item {U x,j;L bits;};
int main(int argc,char**argv){
 if(argc!=5){cerr<<"p k q target\n";return 1;}
 int p=atoi(argv[1]),l=atoi(argv[2]),q=atoi(argv[3]),t=atoi(argv[4]);
 assert(p>=1&&p<=25&&6<=q&&q<30&&q<=l&&l<=33&&t>=0&&t<(1<<q));
 init();
 for(U i=0;i<256;i++)for(U j=0;j<256;j++)if(!mul[i][j])inverse5[i]=j;
 vector<Step> tab(1,Step{Move{0,1u+2+(2<<9)},Move{0,1u+(mul[1][1]<<1)+(mul[2][2]<<9)}});
 vector<L> mask;
 for(int k=6;k<=l;k++){
  U n=1u<<(k-6);
  if(k==q){mask.assign(n,~0ull);mask[t/64]^=1ull<<(t%64);}
  if(k==l)break;
  if(k>=q){
   vector<L> next(2*n);
   for(U i=0;i<n;i++)for(U b=0;b<2;b++){
    auto r=tab[i][b],a=tab[n-1-i][1-b];
    next[b*n+i]=mask[i]&fetch(r.g,mask[r.x])&reverse64(fetch(a.g,reverse64(mask[n-1-a.x])));
   }
   mask.swap(next);
  }
  vector<Step> next(2*n);
  for(U i=0;i<n;i++)for(U b=0;b<2;b++){
   auto a=tab[i][b],d=tab[a.x][b];U high=(1-b)*n;
   next[b*n+i]=Step{Move{high+a.x,a.g},Move{high+d.x,combine(a.g,d.g)}};
  }
  tab.swap(next);
 }
 auto w=wing(0,p),right=wing(1,p);reverse(w.begin(),w.end());w.insert(w.end(),right.begin(),right.end());
 U n=tab.size();L bad=0,total=0;
 cout<<p<<" "<<l<<" "<<q<<" "<<t<<" "<<w.size()<<endl;
 for(auto &s:tab)for(auto &a:s)a.g=inv(a.g);
 const U B=32;Item lanes[B];U done=0,active=0,high=0;
 auto refill=[&](U i){
  if(done<n){
   lanes[i]={done,0,mask[done]};done++;
   if(done%(1<<22)==0)cerr<<done<<" "<<bad<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
  }else lanes[i]={0,0,0};
 };
 for(U i=0;i<B;i++)refill(i);
 do{
  active=0;
  for(U i=0;i<B;i++){
   auto &a=lanes[i];
   if(!a.bits||a.j==w.size()){
    if(a.bits)bad+=__builtin_popcountll(a.bits);
    high=max(high,a.j);refill(i);
   }
   if(a.bits){
    auto b=tab[a.x][w[a.j++]-1];
    a.x=b.x;a.bits=fetch(b.g,a.bits)&mask[a.x];
    active++;total++;
   }
  }
 }while(active||done<n);
 cout<<"miss "<<bad<<" of "<<(1ull<<l)<<" crossings "<<total<<" max "<<high<<endl;
}
