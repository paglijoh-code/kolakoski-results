// Which typed keys (2;b) of depth 26 occur at cuts 2 <= i < N of the Kolakoski sequence?   Usage: keys N
// Section 7.5 of NOTE.md. N = 2400000000 takes about 8 minutes and about 0.25 GB. The key at cut i is the letter K_{i+1}
// with the parities of i, P(i), ..., P^25(i). They are updated by the crossing rule of section 1,
//   g_c(i,t) = (1-i, g_{1+i}^c t);  no value P^j(i) is evaluated. Bit 0 is the first phase.
// Crossing a letter flips bit j by a function of the letter and of bits 0..j-2, so the flips can be tabulated in three
// pieces: bits 0-17, 18-21 and 22-25. The first 10^6 cuts are compared with phases computed from partial sums.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define H 26
static uint32_t cross(int c,uint32_t x,int m){           // c = 0 for the letter 1, c = 1 for the letter 2
  if(!m)return 0; int b=x&1; uint32_t t=cross(b,x>>1,m-1); if(c)t=cross(b,t,m-1); return (b^1)|t<<1; }
static uint32_t *g[2][H+1];                              // g[c][m][x]: crossing at depth m, built level by level
int main(int a,char**v){
  uint64_t N=strtoull(v[1],0,10), S=2*N/3+1000;          // K is stored up to S letters; the reader needs no more
  uint64_t *K=calloc(S/64+2,8);
#define LET(i) (K[(i)>>6]>>((i)&63)&1)                   // 1 iff K_{i+1} = 2
  uint64_t n=0,r=0; int col=0;
  while(n<S){ int len=r==0?1:r==1?2:1+(int)LET(r); for(int k=0;k<len&&n<S;k++,n++)if(col)K[n>>6]|=1ULL<<(n&63); col^=1; r++; }
  for(int c=0;c<2;c++){ g[c][0]=calloc(1,4); }
  for(int m=1;m<=24;m++){ for(int c=0;c<2;c++){ g[c][m]=malloc(4ULL<<m); }
    for(int c=0;c<2;c++)for(uint32_t x=0;x<1u<<m;x++){ int b=x&1; uint32_t t=g[b][m-1][x>>1]; if(c)t=g[b][m-1][t]; g[c][m][x]=(b^1)|t<<1; }
    if(m>1)for(int c=0;c<2;c++)free(g[c][m-1]); }
  // flips of bits 0..17 from bits 0..15; of 18..21 from 0..19; of 22..25 from 0..23
  uint32_t *A[2]; uint8_t *B[2],*C[2];
  for(int c=0;c<2;c++){ A[c]=malloc(4u<<16); B[c]=malloc(1u<<20); C[c]=malloc(1u<<24);
    for(uint32_t x=0;x<1u<<16;x++)A[c][x]=(g[c][24][x]^x)&0x3ffff;
    for(uint32_t x=0;x<1u<<20;x++)B[c][x]=((g[c][24][x]^x)>>18)&15; }
  for(int c=0;c<2;c++)for(uint32_t x=0;x<1u<<24;x++){    // depth 26 from depth 24, by the rule applied twice
    uint32_t w=x; int b=w&1; uint32_t t=w>>1;            // t has 25 bits, the top two being 0
    for(int i=0;i<=c;i++){ int b2=t&1; uint32_t s=t>>1; for(int k=0;k<=b;k++)s=g[b2][24][s]; t=(b2^1)|s<<1; }
    C[c][x]=((((b^1)|t<<1)^x)>>22)&15; }
  for(int c=0;c<2;c++)for(uint32_t x=1;x<1u<<26;x=x*5+3){ uint32_t f=A[c][x&0xffff]|(uint32_t)B[c][x&0xfffff]<<18|(uint32_t)C[c][x&0xffffff]<<22;
    if((x^f)!=cross(c,x,H)){puts("table error");return 1;} }
  enum{Q=1000000}; static uint32_t P[2*Q+2]; for(uint32_t i=0;i<=2*Q;i++)P[i+1]=P[i]+1+LET(i);
  uint64_t *seen=calloc(1u<<20,8),got=0,last=0,bad=0; uint32_t x=0; r=0; uint64_t i=0; col=0;
  while(i<N){ int len=r==0?1:r==1?2:1+(int)LET(r); r++;
    for(int k=0;k<len&&i<N;k++,i++){
      if(i<Q){ uint64_t p=i; for(int j=0;j<H&&p<=2*Q;j++){ bad+=(x>>j&1)!=(p&1); p=P[p]; } }
      if(col&&i>=2){ uint64_t q=1ULL<<(x&63); if(!(seen[x>>6]&q)){seen[x>>6]|=q;got++;last=i;} }
      x^=A[col][x&0xffff]|(uint32_t)B[col][x&0xfffff]<<18|(uint32_t)C[col][x&0xffffff]<<22; }
    col^=1; }
  printf("phases compared with partial sums on the first %d cuts: %lu differences\n",Q,(unsigned long)bad);
  printf("typed keys (2;b) of depth %d at cuts 2 <= i < %lu: %lu of %lu, last new one at cut %lu\n",H,(unsigned long)N,(unsigned long)got,1UL<<H,(unsigned long)last); }
