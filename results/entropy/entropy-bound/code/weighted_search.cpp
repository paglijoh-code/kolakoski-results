// Weighted search: bounds sum m^3 V(label) <= R V(e), where V is a continuation weight (see NOTE.md, Lemma 1).
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
#include <cstdint>
#include <omp.h>
using namespace std;
struct Jump{int g[2];};
vector<Jump> T[24];
int H,K,D,R,J;
using u64=unsigned long long;
vector<int> lens;
struct Stats{
    u64 words=0,vis[24]={},bad=0;
    int num=0,den=1,root=0,arg=0,depth=0;
    void add(Stats const&o){
        words+=o.words;bad+=o.bad;
        for(int i=0;i<=D;++i)vis[i]+=o.vis[i];
        if(1LL*o.num*den>1LL*num*o.den){num=o.num;den=o.den;root=o.root;arg=o.arg;depth=o.depth;}
    }
};
struct Task{
    Stats st;vector<unsigned char>w;
    vector<uint32_t>tag;
    uint32_t id=0;
    int cur,V;
    void go(int d,int x){
        st.vis[d]++;
        if(++id>=(1<<23)){fill(tag.begin(),tag.end(),0);id=1;}
        auto p=tag.data();auto t=T[d].data();int y=x,m=0,mask=(2<<J)-1;
        for(int a:w){
            int k=2*y+a;int a0=p[k]>>9;
            int v=(a0==id)?(p[k]&511):0; ++v; assert(v<512);
            m+=(3*v*(v-1)+1)*lens[k&mask];p[k]=(id<<9)+v;
            if(m>R*V&&d<D)break;
            y=t[y].g[a];
        }
        if(m>R*V&&d<D){go(d+1,x);go(d+1,x+(1<<(d-3)));return;}
        if(m>R*V)st.bad++;
        if(1LL*m*st.den>1LL*st.num*V){st.num=m; st.den=V;st.root=cur;st.arg=x;st.depth=d;}
    }
    void test(int bits){cur=bits;
        w={1};V=1;
        for(int i=0;i<H;++i){
            vector<unsigned char>v;v.reserve(2*w.size());
            int a=(bits>>i)&1;
            for(int c:w){v.push_back(a);if(c)v.push_back(a);a^=1;}
            w.swap(v);
            if(i+1==J+H-18)V=w.size();
        }
        V=max(5,V);st.words++;
        for(int x=0;x<(1<<(K-3));++x)go(K,x);
    }
};
int main(int argc,char**argv){
    assert(argc==7);
    H=atoi(argv[1]);K=atoi(argv[2]);D=atoi(argv[3]);R=atoi(argv[4]);int step=atoi(argv[5]);J=atoi(argv[6]);
    assert(K>=3+J&&K<=D&&D<=21&&H>=2&&H<=18&&step>0&&R<=10000&&J<=10);
    T[0].resize(1);
    lens={1,1};
    for(int d=1;d<=D;d++){
        T[d].resize(1<<d);vector<int> l(2<<d);
        for(int i=0;i<(1<<d);i++){
            int c=i&1,z=T[d-1][i>>1].g[c];
            T[d][i]={{1-c+2*z,1-c+2*T[d-1][z].g[c]}};
            if(d<=J){l[2*i]=lens[2*(i>>1)+c];l[2*i+1]=l[2*i]+lens[2*z+c];}
        }
        if(d<=J)lens.swap(l);
    }
    for(int &l:lens)l=max(l,5);
    Stats all;
    #pragma omp parallel
    {
        Task t;t.tag.resize(2<<D);
        #pragma omp for schedule(dynamic,2)
        for(int i=0;i<(1<<(H-1));i+=step)t.test((i&1)+4*(i>>1));
        #pragma omp critical
        all.add(t.st);
    }
    printf("h=%d k=%d d=%d R=%d J=%d step=%d words=%llu max=%d/%d=%.8f root=%d precision=%d arg=%d refined=%llu\n",H,K,D,R,J,step,all.words,all.num,all.den,1.*all.num/all.den,all.root,all.depth,all.arg,all.bad);
    for(int d=K;d<=D;++d)printf("%d %llu\n",d,all.vis[d]);
}
