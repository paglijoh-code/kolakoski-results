// Lemma 2(c) of the note on parity columns, second program. For each choice of the first n digits (twelve ones, then n-12 free
// ones) the word w_n is written down (note, "Which strings are reached") and walked from each of the 4096 strings y of the last
// 12 digits. Each string met is marked; the walk stops when all 4096 marks are set (looked up every 2048 cuts), else at the end of w_n.
// usage: walk_all n from to    prefixes from..to-1 of 2^(n-12); the whole computation is  walk_all 27 0 32768
// Every string that misses a target is printed with the targets missed.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std; typedef vector<uint8_t> W; alignas(64) static uint16_t T[2][4096];
static unsigned g(int a,int n,unsigned s){ if(!n)return 0; unsigned b=s>>(n-1)&1,t=s&((1u<<(n-1))-1); for(int k=0;k<a;k++)t=g(1+b,n-1,t); return (1-b)<<(n-1)|t; }
#ifndef Q
#define Q 8
#endif
alignas(64) static uint8_t M[Q][4096];
static bool full(){ for(int q=0;q<Q;q++){ uint8_t a=1; for(int t=0;t<4096;t++)a&=M[q][t]; if(!a)return false;} return true; }
int main(int c,char**v){ int n=atoi(v[1]); long f0=atol(v[2]),f1=atol(v[3]); bool ls=c>4; for(int a=1;a<=2;a++)for(int s=0;s<4096;s++)T[a-1][s]=g(a,12,s);
  static long miss[4096]; long bad=0; size_t need=0,mn=~0ull,mx=0;
  for(long p=f0;p<f1;p++){ uint64_t u=((4095ull)<<(n-12))|p; W w(1,1+(u>>(n-1)&1)),o;
    for(int j=1;j<n;j++){int k=1+(u>>(n-1-j)&1);o.clear();o.reserve(2*w.size()+1);for(uint8_t a:w){o.push_back(k);if(a==2)o.push_back(k);k=3-k;}o.push_back(k);w.swap(o);}
    size_t m=w.size(); mn=min(mn,m+1);mx=max(mx,m+1); for(auto&a:w)a--; const uint8_t*wp=w.data();
    for(int y=0;y<4096;y+=Q){ memset(M,0,sizeof M); uint64_t s0=y,s1=y+1,s2=y+2,s3=y+3; for(int q=0;q<Q;q++)M[q][y+q]=1;
#if Q==8
      uint64_t s4=y+4,s5=y+5,s6=y+6,s7=y+7;
#endif
      size_t i=0; bool ok=false;
      while(i<m&&!ok){ size_t e=min(m,i+2048); for(;i<e;i++){const uint16_t*t=T[wp[i]]; s0=t[s0];s1=t[s1];s2=t[s2];s3=t[s3]; M[0][s0]=1;M[1][s1]=1;M[2][s2]=1;M[3][s3]=1;
#if Q==8
          s4=t[s4];s5=t[s5];s6=t[s6];s7=t[s7]; M[4][s4]=1;M[5][s5]=1;M[6][s6]=1;M[7][s7]=1;
#endif
        } if(i>=12288||i==m)ok=full(); }
      if(ok)need=max(need,i); else for(int q=0;q<Q;q++){int k=0;for(int t=0;t<4096;t++)if(!M[q][t]){k++;miss[t]++;} if(k){bad++; if(!ls){printf("MISS n=%d prefix %ld y %d:",n,p,y+q);for(int t=0;t<4096;t++)if(!M[q][t])printf(" %d",t);puts("");}}} } }
  printf("n=%d prefixes %ld..%ld: cuts %zu..%zu; strings that miss a target: %ld; all targets met after at most %zu cuts\n",n,f0,f1-1,mn,mx,bad,need);
  if(ls){printf("missing strings per target:");for(int t=0;t<4096;t++)printf(" %ld",miss[t]);puts("");} }
