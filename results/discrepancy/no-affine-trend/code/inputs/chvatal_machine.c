// Recomputes the input [Ch] (Appendix B of NOTE.md): cc -O2 chvatal_machine.c -o m; ./m 21 616904 1231743   (about 10 s, 150 MB).
// The machine of Lemma 6.3: 21 levels, state = 21 colour bits (bit j = colour of the next run at level j+1; 0 -> letter 1, 1 -> letter 2).
// reads letter a; writes word at level t. Counts (#1,#2) and next state. Then: is every cycle's #1/len <= num/den ?
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int T; 
int main(int n,char**v){ T=atoi(v[1]); int64_t num=atoll(v[2]),den=atoll(v[3]); uint32_t N=1u<<T;
  // tables level by level, innermost first; bit 0 of the state is the colour at the level that reads
  uint32_t*nx=malloc(8ul*N),*n2=malloc(8ul*N); int32_t*c1=malloc(8ul*N),*c2=malloc(8ul*N),*d1=malloc(8ul*N),*d2=malloc(8ul*N); int64_t*w=malloc(16ul*N); int64_t maxlen=0;
  for(uint32_t s=0;s<2;s++)for(int a=1;a<=2;a++){nx[2*s+a-1]=s^1;c1[2*s+a-1]=s?0:a;c2[2*s+a-1]=s?a:0;}
  for(int t=2;t<=T;t++){for(uint32_t s=0;s<(1u<<t);s++)for(int a=1;a<=2;a++){uint32_t r=s>>1;int x=s&1,o1=0,o2=0;
      for(int i=0;i<a;i++){o1+=c1[2*r+x];o2+=c2[2*r+x];r=nx[2*r+x];} n2[2*s+a-1]=(r<<1)|(x^1);d1[2*s+a-1]=o1;d2[2*s+a-1]=o2;}
    void*q; q=nx;nx=n2;n2=q; q=c1;c1=d1;d1=q; q=c2;c2=d2;d2=q;}
  for(uint32_t i=0;i<2*N;i++){int64_t l=c1[i]+c2[i];w[i]=den*c1[i]-num*l;if(l>maxlen)maxlen=l;}
  int64_t*p=calloc(N,8); long it=0; int ch=1; // potential: p[s] = max weight of a path from s (>=0); finite iff no positive cycle
  int64_t top=0;
  while(ch&&it<200000){ch=0;it++; for(int64_t k=0;k<N;k++){uint32_t s=(it&1)?k:N-1-k; int64_t b=p[s];for(int a=0;a<2;a++){int64_t x=w[2*s+a]+p[nx[2*s+a]];if(x>b)b=x;}
      if(b>p[s]){p[s]=b;ch=1;if(b>top)top=b;}} if(top>(int64_t)4e15){break;}}
  printf("levels=%d (d=%d) bound %ld/%ld: %s, sweeps=%ld, max step output=%ld, max path excess #1-(bound)len = %.4f\n",T,T+1,(long)num,(long)den,ch?"NOT settled (positive cycle likely)":"no positive cycle",it,(long)maxlen,(double)top/den);
}
