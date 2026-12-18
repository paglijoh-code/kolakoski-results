/* rgen.c: independent enumeration of the class of twisted self-reading rules with alternation and phase-blind lengths, and structural tests.
 * K's class: 2 phases, alternation q_i=(i-1)%2, |w(0,a)|=|w(1,a)|, words of length 1..3 over {1,2}.
 * T-number reconstruction: words ordered by length then binary (1<->0, 2<->1, MSB first), 14 words;
 *   id = (((i01*14+i02)*14+i11)*14+i12)*3 + 0   (dtab 3 is the first of the three tables).
 * Start: x_1 forced by self-consistency (prefer 1); invalid if neither letter self-consistent when pointer catches up.
 * Output per rule: tag words status(per/invalid/aper) pco1-data balance(max spread of #2 in windows n<=NW on prefix)
 * Usage: rgen N NW            -> all 7056 rules
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char W[14][4]; static int WL[14];
static unsigned char *X;
static long gen(int w[2][3], long N){ /* returns length or -1 */
  long len=0,i=1; int q=0;
  while(len<N){ int a;
    if(i==len+1){ if(W[w[q][1]][0]=='1') a=1; else if(W[w[q][2]][0]=='2') a=2; else return -1; }
    else a=X[i];
    const char*s=W[w[q][a]]; for(int k=0;s[k];k++){ X[++len]=s[k]-'0'; if(len>=N) break;}
    q^=1; i++; }
  return len; }
static long period(long n,long pmax){ long lo=n/2; for(long p=1;p<=pmax;p++){ long j; for(j=lo;j+p<=n;j++) if(X[j]!=X[j+p]) break; if(j+p>n) return p;} return 0; }
int main(int argc,char**argv){
  long N=atol(argv[1]); int NW=atoi(argv[2]);
  int n=0; for(int L=1;L<=3;L++) for(int m=0;m<(1<<L);m++){ for(int k=0;k<L;k++) W[n][k]='1'+((m>>(L-1-k))&1); W[n][L]=0; WL[n]=L; n++; }
  X=malloc(N+8); long *pre=malloc((N+8)*sizeof(long));
  for(int a=0;a<14;a++)for(int b=0;b<14;b++)for(int c=0;c<14;c++)for(int e=0;e<14;e++){
    if(WL[a]!=WL[c]||WL[b]!=WL[e]) continue;
    long id=(((long)(a*14+b)*14+c)*14+e)*3;
    int w[2][3]; w[0][1]=a; w[0][2]=b; w[1][1]=c; w[1][2]=e;
    printf("T%ld %s %s %s %s ",id,W[a],W[b],W[c],W[e]);
    long len=gen(w,N);
    if(len<0){ printf("invalid\n"); continue; }
    long p=period(len,3000);
    if(p) printf("per=%ld ",p); else printf("aper ");
    /* PCO-1 */
    int found=0;
    for(int bb=1;bb<=2;bb++) for(int s=0;s<2;s++){
      int t=1-s; char ch='0'+bb;
      if(strchr(W[w[t][1]],ch)||strchr(W[w[t][2]],ch)) continue;
      const char*u=W[w[s][1]],*v=W[w[s][2]]; int cu=0,cv=0,ou=0,ov=0;
      for(int k=0;u[k];k++) if(u[k]==ch){cu++;ou=k+1;}
      for(int k=0;v[k];k++) if(v[k]==ch){cv++;ov=k+1;}
      if(cu!=1||cv!=1) continue;
      if(ou==ov){ printf("PCO1:b=%d,s=%d,start,%d ",bb,s,ou); found=1;}
      if(WL[w[s][1]]-ou==WL[w[s][2]]-ov){ printf("PCO1:b=%d,s=%d,end,%d ",bb,s,WL[w[s][1]]-ou); found=1;}
    }
    if(!found) printf("noPCO1 ");
    /* balance of letter 2 */
    long M=len<200000?len:200000; pre[0]=0; for(long k=1;k<=M;k++) pre[k]=pre[k-1]+(X[k]==2);
    int maxsp=0; for(int L=1;L<=NW;L++){ long mn=1<<30,mx=-1; for(long k=0;k+L<=M;k++){ long v=pre[k+L]-pre[k]; if(v<mn)mn=v; if(v>mx)mx=v;} if(mx-mn>maxsp) maxsp=mx-mn; }
    printf("spread=%d\n",maxsp);
  }
  return 0; }
