// Unweighted search: bounds the sum of cubed label multiplicities over the 18-step tile of a double. Words over 0,1 denote lengths 1,2.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
#include <cstdint>
using namespace std;
struct Jump{ int g[2];};
vector<Jump> T[26];
int H,K,D,R; // R = target for sum of cubes
using u64=unsigned long long;
struct Stats{
    u64 words=0,letters=0,vis[26]={},bad=0;
    int worst=0,num=0,den=1;
    void add(Stats const&o){
        words+=o.words;letters+=o.letters;bad+=o.bad;
        for(int i=0;i<=D;++i)vis[i]+=o.vis[i];
        worst=max(worst,o.worst); if(1LL*o.num*den>1LL*num*o.den){num=o.num;den=o.den;}
    }
};
struct Task{
    Stats st;vector<unsigned char>w;
    vector<uint32_t>tag;
    uint32_t id=0;
    void go(int d,int x){
        st.vis[d]++;
        if(++id>=(1<<23)){fill(tag.begin(),tag.end(),0);id=1;}
        auto p=tag.data();auto t=T[d].data();int y=x,m=0;
        for(int a:w){int k=2*y+a; int a0=p[k]>>9;int v=(a0==id)?(p[k]&511):0; ++v; assert(v<512); m+=3*v*(v-1)+1;p[k]=(id<<9)+v;if(m>R&&d<D)break;y=t[y].g[a];}
        if(m>R&&d<D){go(d+1,x);go(d+1,x+(1<<(d-3)));return;}
        if(m>R){st.bad++;if(m>=5926)fprintf(stderr,"exception bits=%d d=%d x=%d L=%zu m=%d\n",cur,d,x,w.size(),m);}
        if(1LL*m*st.den>1LL*st.num*int(w.size())){st.num=m; st.den=w.size();}
        st.worst=max(st.worst,m);
    }
    int cur;void test(int bits){cur=bits;
        w={1};
        for(int i=0;i<H;++i){
            vector<unsigned char>v;v.reserve(2*w.size());
            int a=(bits>>i)&1;
            for(int c:w){v.push_back(a);if(c)v.push_back(a);a^=1;}
            w.swap(v);
        }
        st.words++;st.letters+=w.size();
        for(int x=0;x<(1<<(K-3));++x)go(K,x);
    }
};
int main(int argc,char**argv){
    assert(argc==6);
    H=atoi(argv[1]);K=atoi(argv[2]);D=atoi(argv[3]);R=atoi(argv[4]);int step=atoi(argv[5]);
    assert(K>=3&&K<=D&&D<=21&&H>=2&&H<=18&&step>0&&R<=6000);
    T[0].resize(1);
    for(int d=1;d<=D;d++){
        T[d].resize(1<<d);
        for(int i=0;i<(1<<d);i++){
            int c=i&1,z=T[d-1][i>>1].g[c];
            T[d][i]={{1-c+2*z,1-c+2*T[d-1][z].g[c]}};
        }
    }
    Stats all;
    #pragma omp parallel
    {
        Task t;t.tag.resize(2<<D);
        #pragma omp for schedule(dynamic,2)
        for(int i=0;i<(1<<(H-1));i+=step)t.test((i&1)+4*(i>>1));
        #pragma omp critical
        all.add(t.st);
    }
    printf("h=%d k=%d d=%d R=%d step=%d words=%llu total=%llu max=%d worst=%.8f refined_above_target=%llu\n",H,K,D,R,step,all.words,all.letters,all.worst,1.*all.num/all.den,all.bad);
    for(int d=K;d<=D;++d)printf("%d %llu\n",d,all.vis[d]);
}
