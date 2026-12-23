/* Two-sided sequences over {1,2} of range at most r: how many derivatives can stay over {1,2}?
   First program: labelled graphs.
   A_0: states 0..r (the height); reading the letter 2 raises the height by 1, the letter 1 lowers it by 1.
   A_{k+1}: states (q,c), q a state of A_k and c a letter; an edge (q,c) -> (q', other letter) with label l in {1,2}
   whenever A_k can read l letters c from q to q'.
   The labels of the two-sided paths of A_k are the k-th derivatives of the sequences x of range at most r
   for which x and its first k derivatives are over {1,2}.
   After each step the states that lie on no two-sided path are removed, and forward bisimilar states are identified;
   neither changes the set of label sequences. If A_k is empty, there is no such x.
   Prints the number of states of A_0, A_1, ... and the first k for which A_k is empty.
   usage: band_graph r [kmax] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t W;
typedef struct { W n; W *off, *to; } G;                 /* to[e] = target | (label 2 ? TWO : 0) */
#define TWO 0x80000000u
#define ID  0x7fffffffu
static void *get(size_t s){ void *p=malloc(s?s:1); if(!p){fprintf(stderr,"out of memory\n");exit(3);} return p; }
static void drop(G g){ free(g.off); free(g.to); }
static int cmp(const void *a,const void *b){ W x=*(const W*)a,y=*(const W*)b; return x<y?-1:x>y; }
static W uniq(W *v,W m){ if(m<2) return m; if(m==2){ if(v[0]>v[1]){W t=v[0];v[0]=v[1];v[1]=t;} } else qsort(v,m,4,cmp);
  W k=1; for(W i=1;i<m;i++) if(v[i]!=v[k-1]) v[k++]=v[i]; return k; }

static G step(G g){
  G h; h.n=2*g.n; h.off=get(4*((size_t)h.n+1)); size_t cap=2*(size_t)h.n+1024,m=0; h.to=get(4*cap);
  for(W q=0;q<g.n;q++) for(W c=0;c<2;c++){
    W want=c?TWO:0, src=2*q+c; h.off[src]=(W)m; size_t a=m;
#define PUT(x) do{ if(m==cap){cap+=cap/4; h.to=realloc(h.to,4*cap); if(!h.to){fprintf(stderr,"out of memory\n");exit(3);}} h.to[m++]=(x); }while(0)
    for(W e=g.off[q];e<g.off[q+1];e++) if((g.to[e]&TWO)==want){ W p=g.to[e]&ID; PUT(2*p+(1-c));
      for(W f=g.off[p];f<g.off[p+1];f++) if((g.to[f]&TWO)==want) PUT((2*(g.to[f]&ID)+(1-c))|TWO); }
    m=a+uniq(h.to+a,(W)(m-a)); }
  h.off[h.n]=(W)m; drop(g); return h; }

static G trim(G g){
  W n=g.n; size_t m=g.off[n];
  W *roff=calloc((size_t)n+2,4), *from=get(4*m), *in=get(4*(size_t)n), *out=get(4*(size_t)n), *queue; char *dead=calloc((size_t)n+1,1);
  if(!roff||!dead) exit(3);
  for(size_t e=0;e<m;e++) roff[(g.to[e]&ID)+1]++;
  for(W i=0;i<n;i++){ in[i]=roff[i+1]; roff[i+1]+=roff[i]; }
  for(W s=n;s-->0;) for(W e=g.off[s];e<g.off[s+1];e++) from[--roff[(g.to[e]&ID)+1]]=s;   /* now roff[i+1] is the start of i */
  queue=get(4*(size_t)n); W qh=0,qt=0;
  for(W s=0;s<n;s++){ out[s]=g.off[s+1]-g.off[s]; if(!in[s]||!out[s]){dead[s]=1;queue[qt++]=s;} }
  while(qh<qt){ W s=queue[qh++];
    for(W e=g.off[s];e<g.off[s+1];e++){ W t=g.to[e]&ID; if(!dead[t]&&--in[t]==0){dead[t]=1;queue[qt++]=t;} }
    W end=s+1<n?roff[s+2]:(W)m;
    for(W e=roff[s+1];e<end;e++){ W t=from[e]; if(!dead[t]&&--out[t]==0){dead[t]=1;queue[qt++]=t;} } }
  free(roff);free(from);free(in);free(out);
  W *id=queue,k=0,w=0; for(W s=0;s<n;s++) id[s]=dead[s]?0:k++;
  k=0; for(W s=0;s<n;s++){ W a=g.off[s],b=g.off[s+1]; if(dead[s]) continue; W st=w;
    for(W e=a;e<b;e++) if(!dead[g.to[e]&ID]) g.to[w++]=id[g.to[e]&ID]|(g.to[e]&TWO);
    g.off[k++]=st; }
  g.off[k]=w; g.n=k; free(id);free(dead);
  g.off=realloc(g.off,4*((size_t)k+1)); g.to=realloc(g.to,4*(size_t)w+4); return g; }

static G quotient(G g){                                  /* refine by (class, set of (label, class of target)) until stable */
  W n=g.n; W *cl=calloc(n,4),*nc=get(4*(size_t)n),*so=get(4*((size_t)n+1)),*sb=get(4*(size_t)g.off[n]+4); W count=1;
  size_t hs=1; while(hs<2*(size_t)n) hs<<=1; W *tab=get(4*hs);
  for(;;){ W p=0;
    for(W s=0;s<n;s++){ so[s]=p; W a=p; for(W e=g.off[s];e<g.off[s+1];e++) sb[p++]=cl[g.to[e]&ID]|(g.to[e]&TWO); p=a+uniq(sb+a,p-a); }
    so[n]=p; memset(tab,0xff,4*hs); W k=0;
    for(W s=0;s<n;s++){ uint64_t x=cl[s]*0x9e3779b97f4a7c15ULL; for(W i=so[s];i<so[s+1];i++){ x^=sb[i]; x*=0xff51afd7ed558ccdULL; x^=x>>32; }
      size_t j=x&(hs-1); W len=so[s+1]-so[s];
      for(;;j=(j+1)&(hs-1)){ W r=tab[j]; if(r==0xffffffffu){tab[j]=s;nc[s]=k++;break;}
        if(cl[r]==cl[s]&&so[r+1]-so[r]==len&&!memcmp(sb+so[r],sb+so[s],4*(size_t)len)){nc[s]=nc[r];break;} } }
    int stable=k==count; memcpy(cl,nc,4*(size_t)n); count=k; if(stable) break; }
  free(nc);free(so);free(sb);free(tab);
  W k=0,w=0; for(W s=0;s<n;s++){ W a=g.off[s],b=g.off[s+1]; if(cl[s]!=k) continue;      /* first member of a new class */
    W st=w; for(W e=a;e<b;e++) g.to[w++]=cl[g.to[e]&ID]|(g.to[e]&TWO); w=st+uniq(g.to+st,w-st); g.off[k++]=st; }
  g.off[k]=w; g.n=k; free(cl); g.off=realloc(g.off,4*((size_t)k+1)); g.to=realloc(g.to,4*(size_t)w+4); return g; }

int main(int argc,char **argv){
  int r=atoi(argv[1]),K=argc>2?atoi(argv[2]):60;
  G g; g.n=r+1; g.off=get(4*(size_t)(r+2)); g.to=get(8*(size_t)(r+1)); W m=0;
  for(int h=0;h<=r;h++){ g.off[h]=m; if(h>0) g.to[m++]=h-1; if(h<r) g.to[m++]=(h+1)|TWO; } g.off[r+1]=m;
  g=quotient(trim(g)); printf("r=%d states %u",r,g.n); fflush(stdout);
  for(int k=1;k<=K;k++){ g=trim(step(g)); if(!g.n){printf(" | empty at depth %d\n",k);return 0;} g=quotient(g); printf(" %u",g.n); fflush(stdout); }
  printf(" | not empty at depth %d\n",K); return 0; }
