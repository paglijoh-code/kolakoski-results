// Section 9 of NOTE.md on all strings of first letters, over {1,2}. Lengths and excesses #2-#1 are exact integers; printed ratios are double precision.
// A string is an integer, first letter = top bit, bit 0 = letter 1, bit 1 = letter 2. No proof uses this program.
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cmath>
using namespace std; typedef vector<int> V;
static bool ok=true;
static void need(bool b,const char*s){ if(!b){ if(ok) printf("FAIL %s\n",s); ok=false; } }
static V bfs(int s,const V&a,const V&b,const V&ai,const V&bi){   // distances from s in the graph with edges z-g1(z), z-g2(z)
  V d(a.size(),-1),q; q.reserve(a.size()); q.push_back(s); d[s]=0;
  for(size_t h=0;h<q.size();h++){ int z=q[h]; for(int t:{a[z],b[z],ai[z],bi[z]}) if(d[t]<0){ d[t]=d[z]+1; q.push_back(t); } }
  need(q.size()==a.size(),"transitive"); return d; }
int main(){
  const int M=22, N0=M+1, ND=11, NT=16;        // psi_n for n <= M; diameters for n <= ND; T_i for i < NT
  vector<V> A(N0+1),B(N0+1),L(N0+1),S(N0+1); A[0]=B[0]={0}; L[0]=S[0]={1};
  for(int k=0;k<N0;k++){ int N=1<<k; for(V*q:{&A[k+1],&B[k+1],&L[k+1],&S[k+1]}) q->resize(2*N); const V&a=A[k],&b=B[k],&l=L[k],&s=S[k];
    for(int i=0;i<N;i++){ L[k+1][i]=s[i]+s[a[i]]; L[k+1][N+i]=l[i]+l[b[i]]; S[k+1][i]=s[i]; S[k+1][N+i]=l[i];
      A[k+1][i]=N+a[i]; A[k+1][N+i]=b[i]; B[k+1][i]=N+a[a[i]]; B[k+1][N+i]=b[b[i]]; } }
  auto X=[&](int n,int y){ return 2*L[n+1][2*y]-3*L[n][y]; };                      // #2-#1 in the n-fold expansion of a 2
  auto psi=[&](int n,int y){ return X(n,y)/(double)L[n][y]; };
  vector<double> eta(M+1,0),top(M+1,0);
  for(int n=1;n<=M;n++) for(int y=0,N=1<<n;y<N;y++){ int c=N-1-y,z=N-1-B[n][y];
    need(L[n+1][2*y]==L[n+1][2*y+1],"last letter"); need(X(n,y^1)==-X(n,y),"psi(y') = -psi(y)"); need(L[n][z]==L[n][y]&&X(n,z)==X(n,y),"psi(C g2 y) = psi(y)");
    eta[n]=max(eta[n],fabs(psi(n,y)-psi(n,c))); top[n]=max(top[n],fabs(psi(n,y))); }
  printf("  m     e_m      max|r(w)|, |w| = m\n");
  for(int m=0;m<M;m++) printf(" %2d   %.5f   %.5f\n",m,eta[m+1],top[m+1]);
  const double t=1e-12; auto An=[&](int n){ return 5*eta[n]+5*eta[n+1]+2*eta[n+2]; };
  for(int n=1;n+2<=M;n++) for(int y=0,N=1<<n;y<N;y++){ double p=psi(n,y); int a=A[n][y];
    need(fabs(psi(n,a)-p)<=An(n)+t,"Lemma 7(b), g1"); need(fabs(psi(n,B[n][y])-p)<=eta[n]+t,"Lemma 7(b), g2");
    need(fabs(psi(n,A[n][a])-p)<=3*eta[n]+2*eta[n+1]+t,"g1 twice"); need(fabs(psi(n,A[n][a])-p)<=An(n)+t,"g1 twice, A");
    if(n>1) need(fabs(p-psi(n-1,y&(N/2-1)))<=eta[n]+2*eta[n-1]+t,"Lemma 7(a)"); }
  printf("(9.1), the reflection and Lemma 7 for n <= %d: %s\n",M-2,ok?"ok":"NO");
  double sum=0; for(int n=1;n<=M;n++){ if(n>1) sum+=eta[n-1]/2;                    // half the sum of e_0,...,e_(n-2)
    for(int y=0,N=1<<n;y<N;y++) need(fabs(log(L[n][y]/(double)L[n][N-1-y]))<=sum+t,"Corollary 10, first part"); }
  printf("|log(L_n(x)/L_n(Cx))| <= (e_0+...+e_(n-2))/2 for n <= %d: %s\n",M,ok?"ok":"NO");
  auto inv=[](const V&p){ V q(p.size()); for(size_t i=0;i<p.size();i++) q[p[i]]=i; return q; };
  V T(NT,1<<30); { V d=bfs(0,A[NT],B[NT],inv(A[NT]),inv(B[NT])); for(int z=1;z<1<<NT;z++){ int i=0; while(!(z>>(NT-1-i)&1)) i++; T[i]=min(T[i],d[z]); } }
  printf("T_i, i = 0,...,%d:",NT-1); for(int x:T) printf(" %d",x); printf("\n  n  diameter D_n  2(T_0+...+T_(n-1))  max|psi_n|  D_n A_n/2\n");
  int s2=0; for(int n=1;n<=ND;n++){ V ai=inv(A[n]),bi=inv(B[n]); int D=0; for(int y=0;y<1<<n;y++){ V d=bfs(y,A[n],B[n],ai,bi); D=max(D,*max_element(d.begin(),d.end())); }
    s2+=2*T[n-1]; need(D<=s2,"D_n <= 2 sum T_i"); need(top[n]<=D*An(n)/2+t,"(9.2)"); printf(" %2d      %2d            %3d             %.4f      %.4f\n",n,D,s2,top[n],D*An(n)/2); }
  printf("all checks: %s\n",ok?"ok":"NO"); return !ok; }
