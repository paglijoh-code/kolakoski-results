// Upper bounds for the letter imbalance of smooth words over {a,b}, from the finite graph of Theorem 1(c) (one counted row).
// Method: longest-path potentials (Bellman-Ford) in whole numbers of 128 bits.  No cycle search is trusted for an upper bound.
//   potentials a b d find        : looks for good cycles, then certifies a bound a little above the best one
//   potentials a b d cert p q    : certifies that no cycle has (#b - #a)/length > p/q; prints a constant C with
//                                  |#b - #a| <= (p/q)*length + C for every smooth word
//   potentials a b d mean        : sum of |#b - #a| over all tiles of height d, divided by the sum of their lengths
// Graph.  A state is (c_1,...,c_d), the letters that the d levels write next; bit j-1 of the state is 1 if c_j = b.
// One input letter x is one edge.  Level d writes x copies of c_d and then changes c_d; these are x inputs for the d-1 levels below.
// So the edge of the letter x at depth d is the x-fold composition of the edge of the letter c_d at depth d-1.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
using namespace std;
typedef __int128 Z; typedef uint32_t u;
static u N; static int A,B,D;
struct Edge{Z I,L; u to;};                                   // I = #b - #a, L = number of letters written in row 1
static vector<Edge> E[2];                                    // E[0]: input a, E[1]: input b
static Z ab(Z x){return x<0?-x:x;}
static void die(const char*s){printf("STOP: %s\n",s);exit(1);}
static void build(){
  E[0].assign(1,{-1,1,0});E[1].assign(1,{1,1,0});            // depth 0: the input itself is the letter of row 1
  for(int d=1;d<=D;d++){u h=1u<<(d-1); vector<Edge> F[2]; F[0].resize(2*h);F[1].resize(2*h);
    for(u c=0;c<2;c++)for(u s=0;s<h;s++){Edge r={0,0,s}; for(int k=1;k<=B;k++){const Edge&e=E[c][r.to]; r.I+=e.I;r.L+=e.L;r.to=e.to;
        if(k==A||k==B){Edge&f=F[k==B][s+c*h]; f=r; f.to=r.to+(1-c)*h;}}}
    E[0].swap(F[0]);E[1].swap(F[1]);}
  N=1u<<D;}
static vector<Z> H; static vector<u> par;                    // par = 2*source + letter
static Z weight(const Edge&e,Z p,Z q){return q*e.I-p*e.L;}
static void range(Z p,Z q){Z m=0,l=0;for(int x=0;x<2;x++)for(u s=0;s<N;s++){Z i=ab(E[x][s].I);if(i>m)m=i;if(E[x][s].L>l)l=E[x][s].L;}
  long double t=(long double)m*(long double)q+(long double)l*(long double)p; if(t>0x1p120L)die("numbers too large");}
static bool cycle(Z&ci,Z&cl,u&len){                          // best cycle of the parent graph
  vector<u> mark(N,0); u run=0; bool any=false; for(u s=0;s<N;s++){ if(mark[s])continue; run++; u v=s; while(v!=~0u&&!mark[v]){mark[v]=run; v=par[v]==~0u?~0u:par[v]>>1;}
    if(v!=~0u&&mark[v]==run){Z i=0,l=0;u n=0,w=v;do{u e=par[w];i+=E[e&1][e>>1].I;l+=E[e&1][e>>1].L;n++;w=e>>1;}while(w!=v);
      if(!any||(long double)i/(long double)l>(long double)ci/(long double)cl){ci=i;cl=l;len=n;any=true;}}} return any;}
// 1: potentials found, 0: a cycle was found
static int relax(Z p,Z q,Z&ci,Z&cl,u&len,int&sweeps){ range(p,q); H.assign(N,0);par.assign(N,~0u); const Z top=(Z)1<<125;
  for(sweeps=1;;sweeps++){bool ch=false; for(u k=0;k<N;k++){u s=(sweeps&1)?k:N-1-k; for(int x=0;x<2;x++){const Edge&e=E[x][s]; Z t=H[s]+weight(e,p,q); if(t>H[e.to]){if(t>top)die("potential too large");H[e.to]=t;par[e.to]=2*s+x;ch=true;}}}
    if(!ch)return 1;
    if((sweeps&(sweeps-1))==0||sweeps%32==0)if(cycle(ci,cl,len))return 0;}}
static bool certificate(Z p,Z q){for(int x=0;x<2;x++)for(u s=0;s<N;s++){const Edge&e=E[x][s]; if(e.to>=N||H[s]+weight(e,p,q)>H[e.to])return false;}return true;}
static void pr(Z x){if(x<0){putchar('-');x=-x;}char s[50];int n=0;do{s[n++]='0'+(int)(x%10);x/=10;}while(x);while(n)putchar(s[--n]);}
int main(int c,char**v){ if(c<5)die("usage: potentials a b d find | cert p q | mean"); A=atoi(v[1]);B=atoi(v[2]);D=atoi(v[3]); build(); Z ci=0,cl=1;u len=0;int sw;
  if(!strcmp(v[4],"mean")){Z i=0,l=0;for(int x=0;x<2;x++)for(u s=0;s<N;s++){i+=ab(E[x][s].I);l+=E[x][s].L;}
    printf("{%d,%d} d=%d: mean of |#%d - #%d|/length over tiles weighted by length = ",A,B,D,B,A);pr(i);putchar('/');pr(l);printf(" = %.6Le\n",(long double)i/(long double)l);return 0;}
  if(!strcmp(v[4],"cert")){Z p=atoll(v[5]),q=atoll(v[6]); if(!relax(p,q,ci,cl,len,sw)||!certificate(p,q)){printf("{%d,%d} d=%d: not certified\n",A,B,D);return 1;}
    Z m=0,l=0; for(u s=0;s<N;s++){if(H[s]>m)m=H[s]; for(int x=0;x<2;x++)if(E[x][s].L>l)l=E[x][s].L;}
    printf("{%d,%d} d=%d: (#%d - #%d)/length <= %s/%s on every cycle; C is about %.3Le\n",A,B,D,B,A,v[5],v[6],(long double)m/(long double)q+2*(long double)l);return 0;}
  const Z q=1000000000000LL; Z p=1; long double best=0; Z bi=0,bl=1;u bn=0;
  for(;;){ if(relax(p,q,ci,cl,len,sw)){ if(!certificate(p,q))die("certificate wrong"); break;}
    long double r=(long double)ci/(long double)cl; if(r>best){best=r;bi=ci;bl=cl;bn=len;} fprintf(stderr,"  cycle %.6Le, %u edges, %d sweeps\n",r,len,sw);
    p=(Z)(best*(1+1e-4L)*(long double)q)+1; }
  printf("{%d,%d} d=%d: cycle with %u edges, ratio %.8Le = ",A,B,D,bn,best); pr(bi);putchar('/');pr(bl); printf("; certified bound %.8Le; share 1/2 +- %.4Le; %d sweeps\n",(long double)p/(long double)q,(long double)p/(long double)q/2,sw);}
