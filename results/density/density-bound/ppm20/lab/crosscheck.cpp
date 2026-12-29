// Independent checks for the finite guarded-passage calculation.
// The production source is included solely to call its table builder and accessors.
// We recompute every arc via literal groups of up to five rows. The path replay
// uses the checked forward arcs, a direct inverse table for the past, lazy
// derivatives, no trie, and left-first depth-first order.
#define main production_main_not_called
#include "guard.cpp"
#undef main
#include <array>
#include <cassert>
#include <stdexcept>
#include <string>

namespace independent {
using Nat = unsigned;
using Long = long long;
struct Literal {
    Nat finalstate, volume;
    int excess;
    std::vector<Nat> bottom;
};
Literal expand(Nat depth, Nat initial, Nat length) {
    std::vector<Nat> letters{length};
    Literal result{};
    for (int shift=int(depth)-1; shift>=0; --shift) {
        Nat color=1+((initial>>shift)&1);
        std::vector<Nat> out;
        for (Nat a:letters) {
            for (Nat k=0;k<a;++k) {
                ++result.volume;
                result.excess+=color==1 ? -1 : 1;
                out.push_back(color);
            }
            color=3-color;
        }
        result.finalstate=2*result.finalstate + color-1;
        letters.swap(out);
    }
    result.bottom=std::move(letters);
    return result;
}

struct Edge { Nat position, volume; int excess; };
struct Pair { Edge entry[2]; };
using Machine=std::vector<Pair>;
Long price(const Edge &a,int sg) { return 25000LL*sg*a.excess-Long(a.volume); }

// Composition of literal expansions with the lower depth machine.
Edge compose(const Literal &t,Nat lowbits,Nat origin,const Machine &low) {
    Nat state=origin;
    Nat volume=t.volume;
    int bias=t.excess;
    for (Nat symbol:t.bottom) {
        auto &e=low[state].entry[symbol-1];
        state=e.position;
        volume+=e.volume;
        bias+=e.excess;
    }
    return {(t.finalstate<<lowbits)+state,volume,bias};
}
Machine shorter(Nat levels) {
    Machine m(1,Pair{});
    for (Nat p=0;p<levels;p+=5) {
        Nat step=std::min(5u,levels-p);
        Machine next(size_t(1)<<(p+step));
        for (Nat b=0;b<(1u<<step);++b) {
            auto t0=expand(step,b,1),t1=expand(step,b,2);
            for (Nat x=0;x<m.size();++x) {
                auto &z=next[(b<<p)+x];
                z.entry[0]=compose(t0,p,x,m);
                z.entry[1]=compose(t1,p,x,m);
            }
        }
        m.swap(next);
    }
    return m;
}

struct Checker {
    Nat levels,lowbits;
    int sign;
    Nat depthLimit;
    const Node *tested;
    Machine reverseLow;
    Literal topReverse[16][2];
    Nat topStart[16][2]{};
    Checker(Nat d,int sg,Nat cap,const Node *prod):levels(d),lowbits(d-4),
           sign(sg),depthLimit(cap),tested(prod) {
        auto low=shorter(lowbits);
        for (Nat top=0;top<16;++top) {
            for (Nat u=0;u<2;++u) {
                Literal a=expand(4,top,u+1);
                if (!topReverse[a.finalstate][u].bottom.empty())
                    throw std::runtime_error("top inverse collision");
                topStart[a.finalstate][u]=top;
                topReverse[a.finalstate][u]=a;
                #pragma omp parallel for schedule(static)
                for (Nat bottom=0;bottom<(1u<<lowbits);++bottom) {
                    Edge z=compose(a,lowbits,bottom,low);
                    Nat address=(top<<lowbits)+bottom;
                    auto &got=tested[address].move[u];
                    if (z.position!=got.next() || price(z,sign)!=got.cost())
                        std::abort();
                }
            }
        }
        reverseLow.resize(low.size());
        for (Nat i=0;i<low.size();++i)
            for (int k=0;k<2;++k) {
                Edge e=low[i].entry[k];
                Edge &r=reverseLow[e.position].entry[k];
                if (r.volume) throw std::runtime_error("bottom inverse collision");
                r={i,e.volume,e.excess};
            }
        std::printf("verified arcs=%llu levels=%u sign=%d\n",
                    2ULL<<levels,levels,sign);
        std::fflush(stdout);
    }
    Edge predecessor(Nat at,Nat symbol) const {
        Nat hi=at>>lowbits;
        Nat lo=at-(hi<<lowbits);
        const Literal &a=topReverse[hi][symbol-1];
        Edge z{lo,a.volume,a.excess};
        for (auto it=a.bottom.rbegin(); it!=a.bottom.rend(); ++it) {
            const Edge &step=reverseLow[z.position].entry[*it-1];
            z.position=step.position;
            z.excess+=step.excess;
            z.volume+=step.volume;
        }
        z.position+=topStart[hi][symbol-1]<<lowbits;
        return z;
    }
};

// Each level records the still-open run. A level writes its run length
// only when the next run starts. To test a finite word we finish the
// double runs of a temporary copy from low to high. No information from
// this temporary completion survives into the next symbol.
struct Pending {
    unsigned char open[48]{};
    bool insert(Nat i,Nat letter) {
        for (;;) {
            if (i>=sizeof(open)) std::abort();
            Nat old=open[i];
            if (!old) {open[i]=letter;return true;}
            if ((old&3u)==letter) {
                if (old&8u) return false;
                open[i]|=8u;
                return true;
            }
            open[i]=letter|4u;
            if (!(old&12u)) return true; // initial singleton
            letter=(old&8u)?2:1;
            ++i;
        }
    }
    bool valid() const {
        Pending test=*this;
        for (Nat i=0;i<sizeof(open);++i) {
            if (!test.open[i]) return true;
            if ((test.open[i]&8u) && !test.insert(i+1,2)) return false;
        }
        std::abort();
    }
    bool extend(Nat a) {return insert(0,a) && valid();}
};
struct Summary {unsigned long long gate=0,live=0,bad=0; Nat longest=0; Long best=0;};
void right(const Checker &a,Nat state,Long score,Nat n,
           const Pending &word,Summary &cnt) {
    if (n==5) ++cnt.gate;
    if (n>5) {
        ++cnt.live;
        cnt.best=std::max(cnt.best,score);
        cnt.longest=std::max(cnt.longest,n);
    }
    if (n==a.depthLimit) {++cnt.bad;return;}
    auto z=a.tested[state];
    for (Nat digit=1;digit<=2;++digit) {
        Long add=z.move[digit-1].cost();
        if (score+add<=0) continue;
        Pending longer=word;
        if (longer.extend(digit))
            right(a,z.move[digit-1].next(),score+add,n+1,longer,cnt);
    }
}
void left(const Checker &a,Nat central,Nat at,Nat depth,
          Nat reversed,Long value,Summary &cnt) {
    if (depth==6) {
        Pending start{};
        for (Nat k=0;k<6;++k) {
            if (!start.extend(1+(reversed&1u)))return;
            reversed>>=1;
        }
        right(a,central,0,0,start,cnt);
        return;
    }
    for (Nat digit=1;digit<=2;++digit) {
        // Only discard triples here. Full derivatives are tested at the join.
        if (depth>=2 && (reversed&3u)==3*(digit-1)) continue;
        Edge z=a.predecessor(at,digit);
        Long sum=value+price(z,a.sign);
        if (sum<=0)
            left(a,central,z.position,depth+1,2*reversed+digit-1,sum,cnt);
    }
}
int run(int argc,char **argv) {
    if (argc!=6) throw std::runtime_error("usage: crosscheck levels sign cap firstblock blockcount");
    Nat d=std::stoul(argv[1]),cap=std::stoul(argv[3]);
    int sg=std::stoi(argv[2]);
    Nat first=std::stoul(argv[4]),length=std::stoul(argv[5]);
    if (d<9 || d>29 || std::abs(sg)!=1 || cap<6 || cap>4096)
        throw std::runtime_error("range");
    Nat blocksize=std::min(4096u,1u<<d);
    Nat slots=(1u<<d)/blocksize;
    if (first>=slots||!length||length>slots-first)
        throw std::runtime_error("block range");
    Node *prod=table(d,d,25000,sg);
    Checker verifier(d,sg,cap,prod);
    Summary all;
    #pragma omp parallel
    {
        Summary local;
        #pragma omp for schedule(dynamic)
        for (Nat j=first;j<first+length;++j) {
            Nat origin=blocksize*Nat((2654435769ULL*j)%slots);
            for (Nat i=0;i<blocksize;++i)
                left(verifier,origin+i,origin+i,0,0,0,local);
        }
        #pragma omp critical
        {
            all.gate+=local.gate;all.live+=local.live;all.bad+=local.bad;
            all.longest=std::max(all.longest,local.longest);
            all.best=std::max(all.best,local.best);
        }
    }
    std::printf("shard %u %u gate=%llu live=%llu longest=%u max_score=%lld unresolved=%llu\n",
                first,first+length,all.gate,all.live,all.longest,all.best,all.bad);
    release(prod,size_t(1)<<d);
    return 0;
}
}
int main(int argc,char **argv) {return independent::run(argc,argv);}
