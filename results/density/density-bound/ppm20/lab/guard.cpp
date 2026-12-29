// Guarded passage test for Kolakoski. The target is sign*D/L <= 1/q.
// Input phase is the highest bit. A set bit writes the letter 2.
// Numeric ranges are checked independently of compiler assertions.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <climits>
#include <omp.h>
#include <sys/mman.h>
#include <vector>
using u16=uint16_t; using u32=uint32_t; using u64=uint64_t; using i64=int64_t;
[[noreturn]] static void fail(const char *why){std::fprintf(stderr,"ABORT %s\n",why);std::abort();}
static u32 number(const char *s,u32 min,u32 max) {
    char *end=nullptr;
    auto v=std::strtoul(s,&end,10);
    if(end==s||*end||v>max||v<min) fail("invalid integer argument");
    return u32(v);
}

constexpr int NBIT=29;
constexpr u32 MASK=(u32(1)<<NBIT)-1;
struct Link {
    u64 w;
    u32 next() const {return u32(w)&MASK;}
    i64 cost() const {return i64(w>>NBIT)-(i64(w>>63)<<(64-NBIT));}
    static Link make(u32 dest,i64 score) {
        const i64 lim=i64(1)<<(63-NBIT);
        if(dest>MASK||score < -lim||score>=lim) fail("packed arc range");
        return Link{(u64(score)<<NBIT)|dest};
    }
};
struct Node {Link move[2];};
static_assert(sizeof(Node)==16);
static Node *reserveNodes(size_t count) {
    size_t bytes=count*sizeof(Node);
    void *p=mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if(p==MAP_FAILED) fail("table allocation");
#ifdef MADV_HUGEPAGE
    if(bytes>=2097152) (void)madvise(p,bytes,MADV_HUGEPAGE);
#endif
    return static_cast<Node*>(p);
}
static void release(Node *p,size_t count) {
    if(munmap(p,count*sizeof(Node))) fail("table release");
}
static Node *table(unsigned levels,unsigned rows,unsigned q,int sign) {
    Node *old=reserveNodes(1);
    old[0]=Node{};
    for(unsigned depth=1;depth<=levels;++depth) {
        const u32 half=1u<<(depth-1);
        Node *out=reserveNodes(2*half);
        #pragma omp parallel for schedule(static) if(half>=65536)
        for(u32 j=0;j<2*half;++j) {
            const unsigned color=j>>(depth-1);
            const u32 newbit=(j&half)^half;
            const i64 add=depth<=rows ? i64(q)*sign*(color?1:-1)-1 : 0;
            const Link once=old[j&(half-1)].move[color];
            const Link twice=old[once.next()].move[color];
            const i64 z=once.cost()+add;
            out[j].move[0]=Link::make(newbit|once.next(),z);
            out[j].move[1]=Link::make(newbit|twice.next(),z+twice.cost()+add);
        }
        release(old,half); old=out;
    }
    return old;
}

// Four consecutive derivative levels fit into 12 bits.
// 0 empty, x in {1,2} first singleton, x+2 later singleton, x+4 double.
// Above bit 11 the lookup result is 0 (done), 1 or 2 (continue), or 3 (reject).
alignas(64) static u16 trans[4096][2];
static u16 compile_transition(u32 group,unsigned incoming) {
    for(unsigned pos=0;pos<12 && incoming;pos+=3) {
        const unsigned before=(group>>pos)&7, x=incoming;
        if(before==7) fail("invalid recognizer cell");
        unsigned after;
        if(before==0) {after=x;incoming=0;}
        else if((before&1)==(x&1)) {
            if(before>4) return 3u<<12;
            after=x+4; incoming=2;
        } else {
            after=x+2; incoming=before==3||before==4;
        }
        group=(group&~(7u<<pos)) | (after<<pos);
    }
    return group|(incoming<<12);
}
static void setup() {
    for(unsigned v=0;v<4096;++v) {
        bool valid=true;
        for(unsigned pos=0;pos<12;pos+=3) if(((v>>pos)&7)==7)valid=false;
        for(unsigned x=1;x<=2;++x) trans[v][x-1]=valid?compile_transition(v,x):u16(3u<<12);
    }
}
struct Context {
    u64 a=0,b=0;
    bool carry(unsigned x) {
        for(unsigned j=1;j<10;++j) {
            u64 &word=j<5?a:b;
            unsigned pos=12*(j%5);
            u32 g=(word>>pos)&4095;
            u32 z=trans[g][x-1];
            word^=u64((g^z)&4095)<<pos;
            x=z>>12;
            if(!x)return true;
            if(x==3)return false;
        }
        fail("derivative stack exhausted");
    }
    bool append(unsigned bit) {
        unsigned z=trans[a&4095][bit];
        a=(a&~u64(4095))|(z&4095);
        if(z<4096)return true;
        return z<3*4096 && carry(z>>12);
    }
};

// A seed examination using the unique prefix 122, grown by successive runs.
// The state at zero is all zeros. Test all suffixes of length <= h.
static unsigned seed_at(const Node *arcs,unsigned h) {
    constexpr unsigned L=1000000;
    std::vector<u32> letters{0,1,1};
    for(unsigned i=2;letters.size()<L;++i)
        for(unsigned j=0;j<=letters[i];++j)letters.push_back(i&1);
    std::vector<i64> scores{0};
    u32 state=0;
    for(unsigned k=1;k<=L;++k) {
        Link a=arcs[state].move[letters[k-1]];
        scores.push_back(scores.back()+a.cost());
        state=a.next();
        if(k<h)continue;
        unsigned j=1;
        while(j<=h&&scores[k]<=scores[k-j])++j;
        if(j==h+1) {
            std::printf("seed=%u seed_state=%u seed_cost=%lld seed_left=",k,state,(long long)scores[k]);
            for(u32 i=k-h;i<k;i++)std::putchar('1'+letters[i]);
            std::puts("");return k;
        }
    }
    fail("no starting cut verified");
}

// Build the input trie. Read the t letters to the right of the cut in
// increasing order, then h letters to its left in decreasing order.
// At an internal reverse node the online test has read reverse(u y),
// and at a leaf the stored context is recomputed on the forward word u y.
struct Choices {u32 to[2]={0,0};};
struct Trie {
    std::vector<Choices> edge{{}};
    std::vector<Context> leaf{{}};
    unsigned t,h;
    u32 mask;
    Trie(unsigned t_,unsigned h_,unsigned d):t(t_),h(h_),mask((1u<<d)-1) {
        u32 root=visit(0,0,{});if(root!=1)fail("bad trie root");
        std::printf("trie_internal=%zu trie_leaves=%zu\n",edge.size()-1,leaf.size()-1);
    }
    u32 visit(unsigned n,u64 word,Context c) {
        if(n==t) {
            c={};
            for(unsigned i=t;i>0;--i)
                if(!c.append((word>>(i-1))&1))fail("reverse of smooth prefix");
        }
        if(n==t+h) {
            Context f;
            for(unsigned i=n;i>t;--i)
                if(!f.append((word>>(i-1))&1))fail("forward left");
            for(unsigned i=0;i<t;++i)
                if(!f.append((word>>i)&1))fail("forward right");
            if(leaf.size()>10000000)fail("large trie");
            u32 id=leaf.size();
            leaf.push_back(f);return id;
        }
        if(edge.size()>20000000)fail("large trie");
        u32 id=edge.size();
        edge.push_back({});
        for(unsigned x=0;x<=1;++x) {
            Context z=c;
            if(!z.append(x))continue;
            u32 child=visit(n+1,word|(u64(x)<<n),z);
            edge[id].to[x]=child;
        }
        return id;
    }
};
struct Counts {
    u64 live=0,bad=0,gate=0;
    i64 best=0;
    unsigned longest=0;
    void merge(const Counts &y) {
        if(live+y.live<live||bad+y.bad<bad)fail("count overflow");
        if(gate+y.gate<gate)fail("gate merge overflow");
        gate+=y.gate;live+=y.live;bad+=y.bad;best=std::max(best,y.best);longest=std::max(longest,y.longest);
    }
};
struct Path {i64 score; u32 state,tail; Context ctx;};
static_assert(sizeof(Path)==32);
static constexpr unsigned BS=4096, AHEAD=40;
struct Queue {
    Path *p=nullptr;size_t cap=0;
    ~Queue(){std::free(p);}
    void grow(size_t n) {
        if(n<=cap)return;
        if(n>size_t(1)<<28)fail("frontier excessive");
        cap=n+n/8+256;
        std::free(p); p=static_cast<Path*>(std::malloc(sizeof(Path)*cap));
        if(!p)fail("frontier allocation");
    }
};

struct Meet {
    i64 f,back;
    u32 state,rev,pattern;
};
struct Temp {
    std::vector<Meet> a,b;
};
static void explore(const Node *arcs,const Trie &tr,u32 low,u32 count,
                 unsigned limit,Counts &out,Queue *Q,Temp &temp) {
    Queue *prev=Q,*cur=Q+1;
    size_t n=count;
    auto &v=temp.a;
    auto &w=temp.b;
    v.resize(n);
    for(u32 j=0;j<count;++j) v[j]={0,0,low+j,(low+j)^tr.mask,1};
    for(unsigned k=1;k<=tr.t+tr.h;++k) {
        w.clear();
        bool right=k<=tr.t;
        if(v.size()>size_t(1)<<27)fail("excessive crossing width");
        w.reserve(2*v.size());
        for(size_t i=0;i<v.size();++i) {
            if(i+AHEAD<v.size()){
                const Meet &later=v[i+AHEAD];
                __builtin_prefetch(arcs+(right?later.state:later.rev),0,1);
            }
            const Meet &s=v[i];
            Choices ch=tr.edge[s.pattern];
            Node pair=arcs[right?s.state:s.rev];
            for(unsigned x=0;x<2;++x) {
                if(!ch.to[x])continue;
                Link a=pair.move[x];
                if(right) {
                    i64 z=s.f+a.cost(); if(z<=0) continue;
                    w.push_back({z,0,a.next(),s.rev,ch.to[x]});
                } else {
                    i64 z=s.back+a.cost(); if(z>0)continue;
                    w.push_back({s.f,z,s.state,a.next(),ch.to[x]});
                }
            }
        }
        v.swap(w);
        if(v.empty())return;
    }
    n=v.size();
    if(out.gate+n<out.gate)fail("gate count overflow");
    out.gate+=n;
    prev->grow(n);
    for(size_t i=0;i<n;++i)prev->p[i]={v[i].f,v[i].state,0,tr.leaf[v[i].pattern]};
    // Only surviving forward extensions LONGER than t count as 'live'.
    // A missing extension has the universal upper cost t*arc_limit.
    for(unsigned k=tr.t+1;n && k<=limit;++k) {
        cur->grow(n*2);
        Path *dst=cur->p;
        const Path *src=prev->p;
        size_t used=0;
        for(size_t j=0;j<n;++j) {
            if(j+AHEAD<n)__builtin_prefetch(arcs+src[j+AHEAD].state,0,1);
            const Path &w=src[j];
            const Node &rec=arcs[w.state];
            for(unsigned x=0;x<2;++x) {
                const Link a=rec.move[x];
                const i64 score=w.score+a.cost();
                const u32 tail=0;
                if(score<=0)continue;
                Context v=w.ctx;
                if(!v.append(x)) continue;
                out.best=std::max(out.best,score);
                dst[used++]={score,a.next(),tail,v};
            }
        }
        if(out.live+used<out.live)fail("live overflow");
        out.live+=used;
        if(used)out.longest=std::max(out.longest,k);
        if(k==limit){if(out.bad+used<out.bad)fail("bad overflow");out.bad+=used;}
        n=used; std::swap(prev,cur);
    }
}
static void print_stats(Counts s){
    std::printf(" gate=%llu",(unsigned long long)s.gate);
    std::printf(" live=%llu longest=%u max_score=%lld unresolved=%llu",
        (unsigned long long)s.live,s.longest,(long long)s.best,(unsigned long long)s.bad);
}
int main(int argc,char **argv){
    if(argc!=8&&argc!=11&&argc!=12) {
        std::puts("guard levels rows q sign right left cap [block_start block_end shard_size [linear]]");return 1;
    }
    unsigned d=number(argv[1],1,29),r=number(argv[2],1,d),q=number(argv[3],2,10000000);
    int sign=std::strcmp(argv[4],"-1")==0?-1:int(number(argv[4],1,1));
    unsigned t=number(argv[5],0,62),h=number(argv[6],1,63-t),lim=number(argv[7],t+1,65536);
    setup();Trie tr(t,h,d);
    const u32 roots=1u<<d, total=(roots+BS-1)/BS, width=std::min(roots,BS);
    const u32 start=argc>=11?number(argv[8],0,total-1):0;
    const u32 end=argc>=11?number(argv[9],start+1,total):total;
    const u32 batch=argc>=11?number(argv[10],1,total):total;
    const u32 multiplier=argc==12?1:0x9e3779b9u;
    if(argc==12&&std::strcmp(argv[11],"linear"))fail("unrecognized block order");
    double T=omp_get_wtime();
    Node *arcs=table(d,r,q,sign);
    double base=omp_get_wtime();
    std::printf("levels=%u rows=%u q=%u sign=%d right=%u left=%u cap=%u roots=%u width=%u blocks=%u multiplier=%u threads=%d build_s=%.3f\n",
       d,r,q,sign,t,h,lim,roots,width,total,multiplier,omp_get_max_threads(),base-T);
    std::fflush(stdout);
    seed_at(arcs,h);
    Counts result;
    for(u32 lo=start;lo<end;lo+=batch) {
        u32 hi=std::min(lo+batch,end);
        Counts shard;
        double now=omp_get_wtime();
        #pragma omp parallel
        {
            Counts mine;Queue queues[2];Temp pool;
            #pragma omp for schedule(dynamic,1)
            for(u32 j=lo;j<hi;++j) {
                const u32 low=((j*multiplier)&(total-1))*width;
                explore(arcs,tr,low,width,lim,mine,queues,pool);
            }
            #pragma omp critical
            {shard.merge(mine);}
        }
        result.merge(shard);
        std::printf("shard %u %u",lo,hi); print_stats(shard);
        std::printf(" seconds=%.3f elapsed=%.3f\n",omp_get_wtime()-now,omp_get_wtime()-base);
        std::fflush(stdout);
        if(shard.bad)break;
    }
    release(arcs,roots);
    bool full=start==0&&end==total;
    std::printf("total");print_stats(result);
    std::printf(" seconds=%.3f %s\n",omp_get_wtime()-base,result.bad?"CAP_REACHED":full?"EXHAUSTED":"PARTIAL");
    return result.bad?2:0;
}
