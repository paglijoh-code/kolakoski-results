// Independent check of the finite lemma, own code.
// mode L: literal expansion (no transport table, no gap truncation, no reflection)
// mode T: transport with FULL d-bit columns, compared to literal on samples and to truncated columns.
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> W;
static W expandw(const W&w,int ph){W v;v.reserve(2*w.size());int a=1+ph;for(int c:w){for(int k=0;k<c;k++)v.push_back(a);a=3-a;}return v;}
// tile of single letter c with phases bits (lsb first), depth n
static W tile(int c,unsigned long long bits,int n){W w={c};for(int j=0;j<n;j++)w=expandw(w,(bits>>j)&1);return w;}
static int Vof(int c,unsigned bits9){return max(5,(int)tile(c,bits9,9).size());}
// literal labels: word w (row H), column bits col (d bits). returns label per position: letter-1 + 2*bits
static vector<unsigned> literal(const W&w0,unsigned col,int d){
    int l=w0.size();vector<long long> cut(l);for(int i=0;i<l;i++)cut[i]=i;
    vector<unsigned> lab(l,0);W w=w0;
    for(int j=0;j<d;j++){
        int ph=(col>>j)&1;
        vector<long long> p(w.size()+1,0);for(size_t i=0;i<w.size();i++)p[i+1]=p[i]+w[i];
        for(int i=0;i<l;i++){lab[i]|=(unsigned)((cut[i]+ph)&1)<<j;cut[i]=p[cut[i]];}
        if(j+1<d)w=expandw(w,ph);
    }
    for(int i=0;i<l;i++)lab[i]=2*lab[i]+(w0[i]-1);
    return lab;
}
// own transport: adv(c, x, d): phase vector x (d bits) advanced past letter c. recursive, memo-free.
static unsigned adv(int c,unsigned x,int d){ if(d==0)return 0; unsigned i=x&1,y=x>>1; for(int k=0;k<c;k++)y=adv(1+i,y,d-1); return (1-i)|(y<<1);}
static vector<unsigned> A[2]; static int AD=-1;
static void build(int d){AD=d;for(int c=0;c<2;c++){A[c].assign(1u<<d,0);}
    // iterative by precision using recursion formula with tables of lower precision
    vector<unsigned> lo[2];lo[0]={0};lo[1]={0};
    for(int e=1;e<=d;e++){vector<unsigned> hi[2];for(int c=0;c<2;c++){hi[c].resize(1u<<e);for(unsigned x=0;x<(1u<<e);x++){unsigned i=x&1,y=x>>1;for(int k=0;k<=c;k++)y=lo[i][y];hi[c][x]=(1-i)|(y<<1);}}lo[0].swap(hi[0]);lo[1].swap(hi[1]);}
    A[0]=lo[0];A[1]=lo[1];}
static vector<unsigned> transport(const W&w,unsigned col,int d){vector<unsigned> lab(w.size());unsigned u=col;for(size_t i=0;i<w.size();i++){lab[i]=2*u+(w[i]-1);u=A[w[i]-1][u];}return lab;}
static int Vtab[1024];
static long long cost(const vector<unsigned>&lab,bool weighted,vector<int>&cnt,long long *unw=0){
    long long s=0,u=0;for(unsigned k:lab){int v=++cnt[k];long long inc=3LL*v*(v-1)+1;u+=inc;s+=inc*(weighted?Vtab[k&1023]:1);}
    for(unsigned k:lab)cnt[k]=0; if(unw)*unw=u; return s;}
int main(int argc,char**argv){
    string mode=argv[1];
    for(int k=0;k<1024;k++)Vtab[k]=Vof(1+(k&1),k>>1);
    { int mx=0;for(int k=1;k<1024;k+=2)mx=max(mx,Vtab[k]);fprintf(stderr,"max V(double)=%d\n",mx);}
    mt19937_64 rng(12345);
    if(mode=="lit"){ // literal exhaustive, d=12 full 4096 columns, H=2..Hmax ; weighted max and V(e)
        int Hmax=atoi(argv[2]),d=12;vector<int>cnt(2u<<d,0);
        for(int H=2;H<=Hmax;H++){long long bestn=0,bestd=1;long long bu=0;
            for(unsigned root=0;root<(1u<<H);root++){W w=tile(2,root,H);int Ve=max(5,H>9?(int)tile(2,root,H-9).size():1);
                for(unsigned col=0;col<(1u<<d);col++){auto lab=literal(w,col,d);long long u;long long s=cost(lab,true,cnt,&u);bu=max(bu,u);
                    if(s*bestd>bestn*Ve){bestn=s;bestd=Ve;}}}
            printf("literal H=%d d=12 full columns: weighted max %lld/%lld unweighted max %lld\n",H,bestn,bestd,bu);fflush(stdout);}
    }
    if(mode=="tab"){ // transport table vs literal on random samples
        int n=atoi(argv[2]);long long bad=0;
        for(int it=0;it<n;it++){int H=2+rng()%11,d=1+rng()%16;build(d);unsigned root=rng()&((1u<<H)-1),col=rng()&((1u<<d)-1);int c=1+rng()%2;W w=tile(c,root,H);
            auto a=literal(w,col,d),b=transport(w,col,d);if(a!=b)bad++;
            // also recursive adv
            unsigned u=col;for(size_t i=0;i<w.size()&&i<20;i++){unsigned v=adv(w[i],u,d);if(v!=A[w[i]-1][u])bad++;u=v;}}
        printf("table vs literal: %d samples, mismatches %lld\n",n,bad);
    }
    if(mode=="trunc"){ // exhaustive: cost with full d-bit column equals cost with top 3 bits zeroed
        int d=atoi(argv[2]),Hmax=atoi(argv[3]);build(d);vector<int>cnt(2u<<d,0);
        for(int H=2;H<=Hmax;H++){long long bad=0,n=0;long long bestn=0,bestd=1;
            for(unsigned root=0;root<(1u<<H);root++){W w=tile(2,root,H);int Ve=max(5,H>9?(int)tile(2,root,H-9).size():1);
                vector<long long> base(1u<<(d-3)),baseu(1u<<(d-3));
                for(unsigned col=0;col<(1u<<d);col++){long long u;long long s=cost(transport(w,col,d),true,cnt,&u);
                    if(col<(1u<<(d-3))){base[col]=s;baseu[col]=u;if(s*bestd>bestn*Ve){bestn=s;bestd=Ve;}}
                    else if(s!=base[col&((1u<<(d-3))-1)]||u!=baseu[col&((1u<<(d-3))-1)])bad++;n++;}}
            printf("trunc d=%d H=%d nodes %lld mismatches %lld max %lld/%lld=%.4f\n",d,H,n,bad,bestn,bestd,1.*bestn/bestd);fflush(stdout);}
    }
    if(mode=="samp"){ // random H=Hs, precision d, full columns: ratio and truncation invariance; also unary-delay types literal
        int d=atoi(argv[2]),n=atoi(argv[3]);build(d);vector<int>cnt(2u<<d,0);double best=0;long long bad=0,bu=0;
        for(int it=0;it<n;it++){int H=2+rng()%17;unsigned root=rng()&((1u<<H)-1);W w=tile(2,root,H);int Ve=max(5,H>9?(int)tile(2,root,H-9).size():1);
            // check V(e) against the literal definition for the delayed unary type: letter 1, bits 0^(r-1) 1 root, r=18-H
            if(H<18){int r=18-H;unsigned long long bits=((unsigned long long)root<<r)|(1ull<<(r-1));W t18=tile(1,bits,18);if(t18!=w)bad++;int V=max(5,(int)tile(1,bits,9).size());if(V!=Ve)bad++;}
            for(int j=0;j<16;j++){unsigned col=rng()&((1u<<d)-1);long long u;long long s=cost(transport(w,col,d),true,cnt,&u);long long s2=cost(transport(w,col&((1u<<(d-3))-1),d),true,cnt);
                if(s!=s2)bad++;best=max(best,1.*s/Ve);bu=max(bu,u);if(s>3650LL*Ve){printf("VIOLATION H=%d root=%u col=%u s=%lld Ve=%d\n",H,root,col,s,Ve);}}}
        printf("sample d=%d n=%d: mismatches %lld, max weighted ratio %.3f, max unweighted %lld\n",d,n,bad,best,bu);
    }
    if(mode=="wit"){ build(21);vector<int>cnt(2u<<21,0);W w=tile(2,99293,18);for(unsigned col:{896u,150912u,131968u,896u+(1u<<20),896u+(5u<<18)}){long long u;cost(transport(w,col,21),false,cnt,&u);printf("witness col %u len %zu cubes %lld\n",col,w.size(),u);}
        build(18);cnt.assign(2u<<18,0);
        for(auto pr:vector<pair<int,unsigned>>{{17,85994},{18,261727},{18,45549},{17,17468}}){int H=pr.first;W w=tile(2,pr.second,H);int Ve=max(5,(int)tile(2,pr.second,H-9).size());long long b12=0,b18=0;
            // d=12 best over 512, d=18 best over 2^15
            for(unsigned col=0;col<(1u<<15);col++){long long s=cost(transport(w,col,18),true,cnt);b18=max(b18,s);}
            printf("H=%d root=%u Ve=%d: max at d=18 over all columns %lld ratio %.3f\n",H,pr.second,Ve,b18,1.*b18/Ve);}
    }
}
