/* Two-sided sequences over {1,2} of range at most r: how many derivatives can stay over {1,2}?
   Second program, by another method: columns and bitmasks.
   A state is a pair (column s in {0,1}^k, height h in 0..r) at a cut of row k = the k-th derivative.
   The lowest bit of s belongs to row k-1: it is the letter there of the run that comes next (0 = letter 1, 1 = letter 2).
   To read a letter l of row k means to read its k-fold expansion in row 0: it has a net change D, a least and a largest
   prefix sum lo and hi, and a next column N. These maps are deterministic, and N is a permutation of the columns.
   alive[s] is a bitmask of heights. States without a successor or without a predecessor are removed until nothing changes.
   If nothing is left at depth k, there is no x of range at most r for which x and its first k derivatives are over {1,2}.
   No edge lists, no identification of states.
   usage: columns r kmax            (r <= 62) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t U; typedef uint32_t W;
int main(int c,char**v){
  int r=atoi(v[1]),K=atoi(v[2]); U full=(1ULL<<(r+1))-1;
  W *N[2]; int8_t *D[2],*lo[2],*hi[2]; W n=1;            /* level k tables; depth 0: letter 2 = +1, letter 1 = -1 */
  for(int l=0;l<2;l++){N[l]=calloc(1,4);D[l]=malloc(1);lo[l]=malloc(1);hi[l]=malloc(1);D[l][0]=l?1:-1;lo[l][0]=l?0:-1;hi[l][0]=l?1:0;}
  U*al=malloc(8);al[0]=full;
#define SH(x,d) ((d)>=0?((x)<<(d)):((x)>>-(d)))
#define OK(l,s) (hi[l][s]-lo[l][s]>r?0ULL:((full>>hi[l][s])&~((1ULL<<(-lo[l][s]))-1)))
  for(int k=0;k<=K;k++){
    if(k){ /* new column 2*s+b : letter l of row k = b^l in row k-1, then b flips */
      W m=2*n; W*N2[2];int8_t*D2[2],*l2[2],*h2[2]; U*a2=malloc(8L*m);
      for(int l=0;l<2;l++){N2[l]=malloc(4L*m);D2[l]=malloc(m);l2[l]=malloc(m);h2[l]=malloc(m);
        for(W s=0;s<n;s++)for(int b=0;b<2;b++){ int d=0,a=0,z=0; W t=s;
          for(int j=0;j<=l;j++){int x=d+lo[b][t],y=d+hi[b][t]; if(x<a)a=x; if(y>z)z=y; d+=D[b][t]; t=N[b][t];}
          if(z-a>r){a=-63;z=63;d=0;}                      /* never fits: marked, stays so in every later level */
          W q=2*s+b; N2[l][q]=2*t+(1-b);D2[l][q]=d;l2[l][q]=a;h2[l][q]=z;}}
      for(W s=0;s<n;s++)a2[2*s]=a2[2*s+1]=al[s];
      for(int l=0;l<2;l++){free(N[l]);free(D[l]);free(lo[l]);free(hi[l]);N[l]=N2[l];D[l]=D2[l];lo[l]=l2[l];hi[l]=h2[l];}
      free(al);al=a2;n=m; }
    U*pr=malloc(8L*n); int ch=1,it=0;
    while(ch){ ch=0;it++; memset(pr,0,8L*n);
      for(W s=0;s<n;s++) if(al[s]){ U o=0; for(int l=0;l<2;l++){U x=al[s]&OK(l,s); if(x){int d=D[l][s]; o|=SH(SH(x,d)&al[N[l][s]],-d);}}
        if(o!=al[s]){al[s]=o;ch=1;} }
      for(W s=0;s<n;s++) if(al[s]) for(int l=0;l<2;l++){U x=al[s]&OK(l,s); if(x) pr[N[l][s]]|=SH(x,D[l][s]);}
      for(W s=0;s<n;s++){U o=al[s]&pr[s]; if(o!=al[s]){al[s]=o;ch=1;}} }
    free(pr); long cnt=0,col=0; for(W s=0;s<n;s++){cnt+=__builtin_popcountll(al[s]);col+=al[s]!=0;}
    if(c>3)printf("r=%d depth %d states %ld columns %ld rounds %d\n",r,k,cnt,col,it);
    if(!cnt){printf("r=%d empty at depth %d\n",r,k);return 0;} }
  printf("r=%d not empty at depth %d\n",r,K); return 0; }
