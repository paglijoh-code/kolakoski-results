/* beatty.c: exact check: generated fixed point vs D(m)=floor((A m+B+(C m+E)sqrt d)/F) (lower) or ceil(..)-1 (upper).
 * stdin lines: tag w01 w02 w11 w12 b A B C E F d ; argv: N. Exact integer arithmetic (__int128, isqrt). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef __int128 I;
static I isq(I n){ if(n<0) return -1; I r=(I)sqrtl((long double)n); while(r*r>n) r--; while((r+1)*(r+1)<=n) r++; return r; }
static I fdiv(I a,I b){ I q=a/b; if((a%b!=0)&&((a<0)!=(b<0))) q--; return q; }
/* floor(y*sqrt d) and whether exact */
static I flsq(I y,long d,int*ex){ if(y==0){*ex=1;return 0;} I s=isq(y*y*d); *ex=(s*s==y*y*d); if(y>0) return s; return *ex? -s : -s-1; }
int main(int argc,char**argv){ long N=atol(argv[1]); char tag[32],w[4][8]; int b; long long A,B,C,E,F; long d;
 unsigned char*X=malloc(N+8);
 while(scanf("%s %s %s %s %s %d %lld %lld %lld %lld %lld %ld",tag,w[0],w[1],w[2],w[3],&b,&A,&B,&C,&E,&F,&d)==12){
  const char*ww[2][3]={{0,w[0],w[1]},{0,w[2],w[3]}};
  long len=0,i=1; int q=0, bad=0;
  while(len<N){ int a; if(i==len+1){ if(ww[q][1][0]=='1')a=1; else if(ww[q][2][0]=='2')a=2; else {bad=1;break;} } else a=X[i];
    for(const char*s=ww[q][a];*s&&len<N;s++) X[++len]=*s-'0'; q^=1;i++; }
  if(bad){printf("%s invalid\n",tag);continue;}
  long mis[2]={0,0}, first[2]={-1,-1}; I Dp[2]; long nint=0;
  for(long m=0;m<=N;m++){ int ex; I y=(I)C*m+E; I fs=flsq(y,d,&ex); I num=(I)A*m+B+fs;
     I lo=fdiv(num,F); int integ = ex && (num%F==0); I up = integ? lo-1 : lo; /* ceil(z)-1 */
     if(integ) nint++;
     I D[2]={lo,up};
     for(int k=0;k<2;k++){ if(m==0){ if(D[k]!=0){mis[k]++; first[k]=0;} } else { int isb=(D[k]-Dp[k]==1); int ok=(D[k]-Dp[k]==0||isb)&&(isb==(X[m]==b)); if(!ok){mis[k]++; if(first[k]<0) first[k]=m;} } Dp[k]=D[k]; }
  }
  printf("%s %s,%s/%s,%s b=%d N=%ld lower:mism=%ld first=%ld upper:mism=%ld first=%ld intpts=%ld\n",tag,w[0],w[1],w[2],w[3],b,N,mis[0],first[0],mis[1],first[1],nint);
  fflush(stdout);}
 return 0;}
