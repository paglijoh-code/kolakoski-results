// Covering input of section 7.5 of NOTE.md.   Usage: cover J k
// Does every long smooth word, from every entering phase in {0,1}^J, contain a letter 2 with typed key (2;s), for every
// s in {0,1}^J? The search runs over smooth words v from left to right. Each letter of v stands for its k-fold expansion,
// and all 2^(k+J) entering phases are carried: the first k are the colours of the expansions, the last J the entering
// phase of the expanded word. For each s the list keeps the phases for which (2;s) has not been met; a branch ends when
// the list is empty. k = 0 is the plain search. If the program stops, the answer is yes, with the length printed.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXL 100000
static int J,k,M; static uint32_t *g[2]; static uint8_t *H[2],*O[2]; static long nodes,pairs; static int longest; static uint32_t *G[24][2];
// crossing one letter c (0 for the letter 1, 1 for the letter 2) at phase x of m bits, bit 0 first
static uint32_t cross(int c,uint32_t x,int m){ if(!m)return 0; int b=x&1; uint32_t t=cross(b,x>>1,m-1); if(c)t=cross(b,t,m-1); return (b^1)|t<<1; }
typedef struct{signed char last,run,first;}Lev;
static int add(Lev*L,int a){ for(;;L++){ if(!L->last){L->last=a;L->run=1;L->first=1;return 1;}
  if(L->last==a){ if(L->run==2)return 0; L->run=2; a=2; continue; }
  int emit=(L->run==1&&!L->first); L->last=a;L->run=1;L->first=0; if(!emit)return 1; a=1; } }
static uint32_t *buf; static long top; 
static void dfs(int d,const Lev*L,long at,long n,int s){ nodes++; pairs+=n; if(d>longest)longest=d;
  for(int c=0;c<2;c++){ Lev N[48]; memcpy(N,L,sizeof N); if(!add(N,c+1))continue;
    long st=at+n,m=0; for(long i=0;i<n;i++){uint32_t x=buf[at+i]; if(!H[c][x])buf[st+m++]=g[c][x];}
    if(m)dfs(d+1,N,st,m,s); } }
// H[c][x]=1 iff the k-fold expansion of the letter c, with colours and entering phase x, contains a letter 2 with key (2;s)
static void hits(uint32_t s){ uint32_t Q=1u<<J; for(uint32_t x=0;x<Q;x++){O[0][x]=0;O[1][x]=x==s;}
  for(int j=1;j<=k;j++){ for(uint32_t x=0;x<Q<<j;x++){int b=x&1;uint32_t t=x>>1; H[0][x]=O[b][t]; H[1][x]=O[b][t]|O[b][G[j-1][b][t]];}
    uint8_t*y; for(int c=0;c<2;c++){y=H[c];H[c]=O[c];O[c]=y;} }
  for(int c=0;c<2;c++){uint8_t*y=H[c];H[c]=O[c];O[c]=y;} }
int main(int a,char**v){ J=atoi(v[1]);k=atoi(v[2]);M=J+k; uint32_t S=1u<<M,Q=1u<<J; buf=malloc(400000000L);
  for(int j=0;j<=k;j++)for(int c=0;c<2;c++){G[j][c]=malloc(4L*(Q<<j)); for(uint32_t x=0;x<Q<<j;x++)G[j][c][x]=cross(c,x,J+j);}
  for(int c=0;c<2;c++){g[c]=G[k][c];H[c]=malloc(S);O[c]=malloc(S);}
  int per=0; for(uint32_t s=0;s<Q;s++){ hits(s); Lev L[48]; memset(L,0,sizeof L); for(uint32_t x=0;x<S;x++)buf[x]=x; longest=0; dfs(0,L,0,S,s); if(longest>per)per=longest; }
  printf("J=%d k=%d: search ends for all %u keys; longest v missing a key: %d letters; words visited %ld, (word, phase) pairs %ld\n",J,k,Q,per,nodes,pairs);
  // a smooth word of length n has, k derivatives down, at least (n+4)/2^k-4 complete letters
  printf("  so every smooth word of length >= %ld meets every key (2;s) from every entering phase\n",((long)per+5)*(1L<<k)-4); }
