// Appendix B of NOTE.md: excludes Pisot numbers from [lo,hi] without the published list. c++ -O2 pisot_schur.cpp -o p; ./p 1.499 1.501
// Exclude Pisot numbers in [lo,hi]. If theta is Pisot with minimal polynomial P of degree s, Q=z^s P(1/z), u0=|P(0)|, then
// f=+-P/Q has integer Taylor coefficients u_n, one pole 1/theta in the disc, |f|=1 on the circle, so g=f(1-theta z)/(theta-z)
// is holomorphic with |g|<=1: g_n=(u_n-theta u_{n-1}+g_{n-1})/theta, and all Schur parameters of g have modulus <=1.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std; typedef double D;
static D dn(D x){return nextafter(x,-INFINITY);} static D up(D x){return nextafter(x,INFINITY);}
struct I{D a,b;}; 
static I operator+(I x,I y){return{dn(x.a+y.a),up(x.b+y.b)};} static I operator-(I x,I y){return{dn(x.a-y.b),up(x.b-y.a)};}
static I operator*(I x,I y){D p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static bool divi(I x,I y,I&z){if(y.a<=0)return false; I iv={dn(1/y.b),up(1/y.a)}; z=x*iv; return true;}
long nodes=0,maxn=0,cut=0; long LIM; int MAXD; vector<long> u; 
// returns: -1 infeasible (rigorous), 1 ok with [lo,hi] for next u, 0 undecided (theta interval too wide)
int eval(I th,D&lo,D&hi){ int n=u.size(); vector<I> g(n); I one={1,1};
  for(int k=0;k<n;k++){I a={(D)u[k],(D)u[k]}; if(k)a=a-th*I{(D)u[k-1],(D)u[k-1]}+g[k-1]; divi(a,th,g[k]);}
  // Schur algorithm on power series num/den; h_{j+1}=(h-c)/(z(1-c h)); track also range of next coefficient of g
  // next coefficient of g: affine in next parameter: g_n = E + W*gam, |gam|<=1, W=prod(1-c^2). E obtained with gam=0.
  vector<I> A=g,B(n,I{0,0}); B[0]=one; vector<I> c(n); I W=one;
  for(int j=0;j<n;j++){ I q; if(!divi(A[0],B[0],q))return 0; c[j]=q; if(q.a>1||q.b<-1)return -1; if(q.a<=-1||q.b>=1){ if(j<n-1)return 0; q.a=max(q.a,-1.0);q.b=min(q.b,1.0);c[j]=q;}
    // a last parameter touching +-1 is only clipped: the forward step below does not divide by it
    {D x=max(fabs(q.a),fabs(q.b)),y=(q.a<=0&&q.b>=0)?0:min(fabs(q.a),fabs(q.b)); W=W*I{max(0.0,dn(1-up(x*x))),up(1-dn(y*y))};}
    int m=A.size(); vector<I> A2(m-1),B2(m-1); for(int k=0;k<m-1;k++){A2[k]=A[k+1]-q*B[k+1];B2[k]=B[k]-q*A[k];} A=A2;B=B2; if(m==1)break;}
  // forward: h with next parameter 0, series to order n: h_n:=0; h_{j}=(c+z h)/(1+c z h)
  vector<I> N(1,I{0,0}),M(1,one); for(int j=n-1;j>=0;j--){int m=N.size();vector<I>N2(m+1,I{0,0}),M2(m+1,I{0,0});
    for(int k=0;k<m;k++){N2[k]=N2[k]+c[j]*M[k];N2[k+1]=N2[k+1]+N[k];M2[k]=M2[k]+M[k];M2[k+1]=M2[k+1]+c[j]*N[k];}N=N2;M=M2;}
  // E = coefficient n of N/M, using known g_k: N_n = sum M_k g_{n-k}, M_0=1
  I E=N[n]; for(int k=1;k<=n;k++)E=E-M[k]*g[n-k];
  I R=E+W*I{-1,1}; I U=th*R-g[n-1]+th*I{(D)u[n-1],(D)u[n-1]}; lo=U.a;hi=U.b; return 1;}
void rec(D a,D b){ if(cut)return; if(++nodes>LIM){cut=1;printf("  node limit; prefix:");for(long x:u)printf(" %ld",x);printf(" theta in [%.12f,%.12f]\n",a,b);return;}
  if((int)u.size()>MAXD){cut=1;printf("  surviving prefix:");for(long x:u)printf(" %ld",x);printf(" ... theta in [%.12f,%.12f]\n",a,b);return;}
  maxn=max(maxn,(long)u.size()); D lo,hi; int r=eval({a,b},lo,hi); if(r<0)return;
  if(r==0||hi-lo>1.5){ // too wide? bisect if theta width matters, else branch
    if(r==0||b-a>1e-3/pow(1.5,u.size())){D m=(a+b)/2; if(m<=a||m>=b){cut=1;printf("  precision exhausted\n");return;} rec(a,m);rec(m,b);return;}}
  long p=(long)ceil(lo),q=(long)floor(hi); if(u.size()==1)p=max(p,1L); // u1=0 gives c1=-1 for every theta, i.e. f=1: not a Pisot number
  for(long x=p;x<=q;x++){u.push_back(x);rec(a,b);u.pop_back();}}
int main(int c,char**v){D a=atof(v[1]),b=atof(v[2]);LIM=c>3?atol(v[3]):50000000;MAXD=c>4?atoi(v[4]):60;
  a=dn(a);b=up(b); for(int s=1;s<=1;s++){u={1};rec(a,b);} // |P(0)|<theta<2 so u0=1
  printf("[%.4f,%.4f]: %s; nodes %ld, longest prefix %ld\n",a,b,cut?"NOT excluded":"no Pisot number",nodes,maxn);}
