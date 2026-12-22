// In the comments: column = ray of first letters; colour = first letter.
// All colour strings of length n <= 22: the inequalities proved in NOTE.md, and the largest ratios seen (which prove nothing).
// A string is an integer, first colour = top bit, bit 0 = colour 1, bit 1 = colour 2 (or 3 in the second part).
#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std; typedef vector<int> V;
static bool ok=true;
static void need(bool b,const char*s){ if(!b){ if(ok) printf("FAIL %s\n",s); ok=false; } }
int main(){
  const int NM=22; vector<V> A(NM+1),B(NM+1),L(NM+1),S(NM+1); A[0]=B[0]={0}; L[0]=S[0]={1};
  for(int k=0;k<NM;k++){ int N=1<<k; for(V*q:{&A[k+1],&B[k+1],&L[k+1],&S[k+1]}) q->resize(2*N); const V&a=A[k],&b=B[k],&l=L[k],&s=S[k];
    for(int i=0;i<N;i++){ L[k+1][i]=s[i]+s[a[i]]; L[k+1][N+i]=l[i]+l[b[i]]; S[k+1][i]=s[i]; S[k+1][N+i]=l[i];
      A[k+1][i]=N+a[i]; A[k+1][N+i]=b[i]; B[k+1][i]=N+a[a[i]]; B[k+1][N+i]=b[b[i]]; } }
  printf("  n   L(z)/L(Cz)  S(z)/L(Cz)  L(2v)/L(1v)  max L/min L  S(1w)/L(2Cw)  (B)\n");
  bool one=true; double r6=0;           // r6: a 1 against the block 22, all n
  for(int n=1;n<=NM;n++){ int N=1<<n,h=N/2; const V&a=A[n],&b=B[n],&l=L[n],&s=S[n]; double r1=0,r2=0,r3=0,r4=0,r5=0; int hi=0,lo=1<<30;
    for(int z=0;z<N;z++){ int c=N-1-z; r1=max(r1,l[z]/(double)l[c]); r2=max(r2,s[z]/(double)l[c]); hi=max(hi,l[z]); lo=min(lo,l[z]);
      need(s[z]<=l[z],"S<=L"); need(l[N-1-b[z]]==l[z]&&s[N-1-a[z]]==s[z],"reflections");
      need(l[z]<s[z]+l[a[z]]+s[b[a[z]]],"Lemma 3a"); need(l[z]<s[z]+s[a[z]]+l[a[a[z]]],"Lemma 3b");
      // (S1) for z = 1..., and (B): a 1 against the block 221 on the other side of the cut
      if(z<h){ r4=max(r4,s[z]/(double)l[c]); }
      r6=max(r6,s[z]/(double)(l[c]+l[b[c]])); r5=max(r5,s[z]/(double)(l[c]+l[b[c]]+s[b[b[c]]])); }
    one=one&&r4<=1&&r5<=1&&r6<=1;
    for(int u=0;n>=2&&u<N/4;u++) need(s[N/4+u]==L[n-2][u]&&s[u]==S[n-1][u]&&l[N-1-u]>=L[n-1][h-1-u],"(Q) from (S1)");
    for(int v=0;v<h;v++){ r3=max(r3,l[h+v]/(double)l[v]); if(n>=2) need(l[h+v]>l[v],"Theorem 2");
      if(n>=2&&v>=h/2) need(l[v]<=L[n-1][v],"Lemma 2"); }
    // proof of Theorem 1: z = 1u, u = g2 q
    const V&l1=L[n-1],&s1=S[n-1],&a1=A[n-1],&b1=B[n-1]; int M=h;
    for(int q=0;q<M;q++){ int u=b1[q],cq=M-1-q; int Lam=l[u]; need(l[N-1-u]==l1[q]+l1[cq],"identity in Theorem 1");
      need(Lam==s1[u]+s1[a1[u]]&&l1[M-1-u]==l1[q],"Theorem 1, step 1"); need(l[M-1-a1[q]]==s1[q]+s1[cq],"Theorem 1, step 3"); }
    if(n%2==0) printf(" %2d   %.4f      %.4f      %.4f       %.4f       %.4f         %.4f\n",n,r1,r2,r3,hi/(double)lo,r4,r5); }
  printf("all inequalities and identities over {1,2} hold: %s\n",ok?"yes":"NO");
  printf("(S1) for z = 1... and (B) hold with constant 1 for n <= %d: %s;  a 1 against the block 22: largest ratio %.4f\n",NM,one?"yes":"NO",r6);
  // over {1,3}: crossing any letter complements the ray
  vector<int> x={1},y={1}; double m1=0,m2=0,m3=0; bool ok3=true;
  for(int n=1;n<=20;n++){ int N=1<<(n-1); vector<int> X(2*N),Y(2*N);
    for(int i=0;i<N;i++){ int c=N-1-i; X[i]=x[i]; Y[i]=2*x[i]+x[c]; X[N+i]=y[i]; Y[N+i]=2*y[i]+y[c]; } x=X;y=Y; int hi=0,lo=1<<30; m1=m2=0;
    for(int i=0;i<2*N;i++){ int c=2*N-1-i; ok3&=(y[i]<=3LL*(x[i]+y[c]))&&(x[i]<=5LL*y[c])&&(y[i]<=18LL*y[c])&&(y[i]<=3LL*(y[c]+x[i])); m1=max(m1,y[i]/(double)y[c]); m2=max(m2,x[i]/(double)y[c]); hi=max(hi,y[i]); lo=min(lo,y[i]); }
    m3=hi/(double)lo; if(n%5==0) printf("{1,3} n=%2d  L(z)/L(Cz) %.3f  S(z)/L(Cz) %.3f  max L/min L %.1f\n",n,m1,m2,m3); }
  printf("all inequalities over {1,3} hold: %s\n",ok3?"yes":"NO"); return !(ok&&ok3); }
