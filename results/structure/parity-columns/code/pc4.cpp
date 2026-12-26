// Variable-depth target search using three moves. Crossing tables adapted from avoid_rounds.cpp.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <chrono>
using namespace std; typedef uint64_t u64; typedef uint32_t u32; typedef vector<u64> BM;
struct El{u64 m[6];}; static vector<El> el; static vector<u64> por; static unordered_map<u64,u32> id; static vector<uint8_t> pm; static int TOP;
static inline int act(u64 P,int y){int z=1,r=0; for(int d=5;d>=0;d--){int b=(y>>d)&1; r=2*r+(b^((P>>z)&1)); z=2*z+b;} return r;}
static u32 add(u64 P){auto it=id.find(P); if(it!=id.end())return it->second; El e; for(int d=0;d<6;d++){e.m[d]=0;int sh=32>>d; for(int z=0;z<(1<<d);z++)if((P>>((1<<d)|z))&1)e.m[d]|=(((u64)1<<sh)-1)<<(z*2*sh);} el.push_back(e);por.push_back(P);u32 k=el.size()-1;id[P]=k;return k;}
static u32 mul(u32 q,u32 p){u64 P=por[p],Q=por[q],R=0; for(int d=0;d<6;d++)for(int z=0;z<(1<<d);z++){int im=act(P,z<<(6-d))>>(6-d); R|=(((P>>((1<<d)|z))^(Q>>((1<<d)|im)))&1)<<((1<<d)|z);} return add(R);}
static inline u64 pull(u64 w,const El&e){for(int d=0;d<6;d++){int sh=32>>d;u64 t=((w>>sh)^w)&e.m[d];w^=t^(t<<sh);}return w;} // y -> w[s(y)]
static inline u64 push(u64 w,const El&e){for(int d=5;d>=0;d--){int sh=32>>d;u64 t=((w>>sh)^w)&e.m[d];w^=t^(t<<sh);}return w;} // image of the set w under s
struct GS{u32 g,s;}; static vector<GS> tb[3][32];
static unordered_map<u64,u32> mc; static u32 mulc(u32 q,u32 p){u64 k=((u64)q<<32)|p;auto it=mc.find(k);if(it!=mc.end())return it->second;u32 r=mul(q,p);if(mc.size()<3000000)mc[k]=r;return r;}
static GS cr1(int a,int L,u32 h){int b=(h>>(L-1))&1;u32 x=h&((1u<<(L-1))-1);const auto&t=tb[1+b][L-1];GS r=t[x];if(a==2){GS q=t[r.g];r.g=q.g;r.s=mulc(q.s,r.s);}r.g|=(u32)(1-b)<<(L-1);return r;}
static void init(int top){TOP=top; int T6[3][64]; vector<int> t[3];t[1]=t[2]={0};for(int j=1;j<=6;j++){vector<int> s[3];for(int a=1;a<=2;a++){s[a].resize(1<<j);for(int y=0;y<(1<<j);y++){int b=y>>(j-1),d=y&((1<<(j-1))-1);for(int k=0;k<a;k++)d=t[1+b][d];s[a][y]=((1-b)<<(j-1))|d;}}t[1]=s[1];t[2]=s[2];}
  for(int a=1;a<=2;a++)for(int y=0;y<64;y++)T6[a][y]=t[a][y];
  for(int a=1;a<=2;a++){u64 P=0;for(int d=0;d<6;d++)for(int z=0;z<(1<<d);z++){int y=z<<(6-d);if(((T6[a][y]^y)>>(5-d))&1)P|=(u64)1<<((1<<d)|z);}tb[a][0].push_back({0,add(P)});}
  for(int L=1;L<=top;L++)for(int a=1;a<=2;a++){tb[a][L].resize(1u<<L);for(u32 h=0;h<(1u<<L);h++)tb[a][L][h]=cr1(a,L,h);}
  mc.clear(); pm.resize(64*el.size());for(size_t e=0;e<el.size();e++)for(int y=0;y<64;y++)pm[64*e+y]=act(por[e],y);}
static u64 cross(int a,int l,u64 s){ if(l-6<=TOP){GS q=tb[a][l-6][s>>6];return ((u64)q.g<<6)|pm[64*q.s+(s&63)];} u64 b=s>>(l-1)&1,x=s&((1ull<<(l-1))-1);for(int k=0;k<a;k++)x=cross(1+b,l-1,x);return ((1-b)<<(l-1))|x;}
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
// for every block h of level L: f(h, image block, element steps) with one or two table steps
template<class F> static inline void step(int a,int L,u32 h,F f){ if(L<=TOP){GS q=tb[a][L][h];f(q.g,q.s,0xffffffffu);} else {u32 b=(h>>(L-1))&1,x=h&((1u<<(L-1))-1),hi=(1-b)<<(L-1);const auto&t=tb[1+b][L-1];GS q=t[x];if(a==1)f(hi|q.g,q.s,0xffffffffu);else{GS r=t[q.g];f(hi|r.g,q.s,r.s);}}}
#include <cassert>
#include <algorithm>
using Word=vector<int>;
static Word side(int p,int a){
    Word w;
    while(p--){
        Word v; int b=a;
        for(int x:w){v.insert(v.end(),x,b);b=3-b;}
        v.push_back(b); w.swap(v);
    }
    return w;
}
static u64 duplicate32(u64 v){
    // Copy each membership bit to the two possible continuations.
    u64 ans=0;
    for(int j=0;j<32;j++) ans|=(((v>>j)&1)*3ull)<<(2*j);
    return ans;
}
int main(int argc,char**argv){
    if(argc!=6) return 2;
    int q=atoi(argv[1]),L=atoi(argv[2]),p=atoi(argv[3]);
    u64 target=strtoull(argv[4],nullptr,10);
    int extra=atoi(argv[5]);
    if(extra<0||extra>10||q<7||q>L||L>32||p<1||p>18||target>=(1ull<<q))return 2;
    init(L-6);
    BM A(1ull<<(q-6),~0ull);
    A[target>>6]&=~(1ull<<(target&63));
    for(int l=q;l<L;l++){
        size_t len=A.size(); BM B(2*len);
        for(int b=0;b<2;b++){
            const auto& incoming=tb[2-b][l-6];
            const auto& outgoing=tb[1+b][l-6];
            for(size_t i=0;i<len;i++){
                GS t=incoming[i];
                B[b*len+t.g]=push(A[i],el[t.s]);
            }
            for(size_t i=0;i<len;i++){
                size_t k=b*len+i;
                GS t=outgoing[i];
                B[k]&=A[i] & pull(A[t.g],el[t.s]);
                B[k]&=duplicate32(A[k/2]>>(32*(k%2)));
            }
        }
        A.swap(B);
        u64 count=0;for(u64 x:A)count+=__builtin_popcountll(x);
        printf("width %d live %llu\n",l+1,(unsigned long long)count);fflush(stdout);
    }
    auto w=side(p,1);reverse(w.begin(),w.end());
    auto right=side(p,2);w.insert(w.end(),right.begin(),right.end());
    u64 total=0;int longest=0;
    vector<u64> candidates;
    // For each high prefix, follow all 64 suffixes surviving along the word.
    #pragma omp parallel for schedule(dynamic,4096) reduction(+:total) reduction(max:longest)
    for(int j=0;j<(int)A.size();j++){
        u64 mask=A[j];u32 state=j;
        int z=0;
        while(mask&&z<(int)w.size()){
            GS t=tb[w[z++]][L-6][state];
            state=t.g;mask=push(mask,el[t.s])&A[state];
        }
        if(mask){
            total+=__builtin_popcountll(mask);
            if(extra){
                vector<u32> sections;
                state=j;
                for(int a:w){ GS t=tb[a][L-6][state];sections.push_back(t.s);state=t.g; }
                for(auto it=sections.rbegin();it!=sections.rend();it++)mask=pull(mask,el[*it]);
                #pragma omp critical
                {
                    while(mask){
                        candidates.push_back(64ull*j+__builtin_ctzll(mask));
                        mask&=mask-1;
                    }
                }
            }
        }
        longest=max(longest,z);
    }
    printf("q %d width %d p %d target %llu size %zu max_steps %d survivors %llu\n",q,L,p,(unsigned long long)target,w.size(),longest,(unsigned long long)total);
    fflush(stdout);
    if(!extra)return total?1:0;
    assert(candidates.size()==total);
    vector<Word> waves(1,w);
    for(int r=1;r<=extra&&!candidates.empty();r++){
        vector<Word> next;
        for(auto& parent:waves)for(int c:{1,2}){
            Word v;
            for(int a:parent){v.insert(v.end(),a,c);c=3-c;}
            next.push_back(v);
        }
        waves.swap(next);
        vector<u64> later;
        #pragma omp parallel for schedule(dynamic,256)
        for(size_t i=0;i<candidates.size();i++)for(int b:{0,1}){
            u64 m=2*candidates[i]+b,y=m&((1ull<<L)-1);
            auto alive=[&](){return (A[y>>6]>>(y&63))&1;};
            if(!alive())continue;
            for(int a:waves[m>>L]){
                y=cross(a,L,y);
                if(!alive())break;
            }
            if(alive()){
                #pragma omp critical
                later.push_back(m);
            }
        }
        candidates.swap(later);
        printf("extension %d survivors %zu\n",r,candidates.size());fflush(stdout);
    }
    return candidates.empty()?0:1;
}
