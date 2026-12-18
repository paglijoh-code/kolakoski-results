// Independent three-way label count. Uses the successive lengths of runs to
// build the transport of a single column, and explicit small counters.
// Enumerates both orientations of row 2, with no reflection reduction.
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <cstdint>
#include <tuple>
#include <omp.h>
using namespace std;
constexpr int D=18;
struct Tab{unsigned next[2];};
vector<Tab> t[D+1];
using V=vector<int>;
int main(int argc,char**argv){
    unsigned step=argc==1?1:atoi(argv[1]); assert(step>0);
    t[0].resize(1);
    for(int d=1;d<=D;d++){
        t[d].resize(1<<d);
        for(unsigned state=0;state<(1u<<d);++state){
            unsigned lower=state>>1, start=state&1;
            for(int j=0;j<2;j++){
                lower=t[d-1][lower].next[start];
                t[d][state].next[j]=(lower<<1)+(1-start);
            }
        }
    }
    int price[2][512];
    for(int c=1;c<=2;c++)for(int x=0;x<512;x++){
        V a={c},b;
        for(int j=0;j<9;j++){
            b.clear();int z=1+((x>>j)&1);
            for(int t:a){b.insert(b.end(),t,z);z=3-z;}
            a.swap(b);
        }
        price[c-1][x]=max(5,int(a.size()));
    }
    for(int H=2;H<=18;H++){
    tuple<int,int,int> best={-100000000,0,0};
    long long count=0,weight=0;
    #pragma omp parallel reduction(+:count,weight)
    {
        V a,b,path,stack; vector<unsigned char> mult(2<<D);
        tuple<int,int,int> win={-100000000,0,0};
        #pragma omp for schedule(dynamic,4)
        for(unsigned root=0;root<(1u<<H);root+=step){
            a={2};int cap=5;
            for(int j=0;j<H;j++){
                b.clear();
                int p=1+((root>>j)&1);
                for(int i:a){
                    for(int k=0;k<i;k++)b.push_back(p);
                    p=3-p;
                }
                a.swap(b); if(j==H-10)cap=max(5,int(a.size()));
            }
            count++;weight+=a.size();
            // All rows start at d=12. Stop only after a valid bound on all refinements.
            for(int z=0;z<512;z++){
                stack={4096+z};
                while(!stack.empty()){
                    int mask=stack.back();stack.pop_back();
                    int d=31-__builtin_clz(mask),u=mask-(1<<d),score=0;
                    auto q=t[d].data();path.clear();
                    for(int c:a){
                        int k=u+((c-1)<<d);
                        int m=mult[k]++;
                        path.push_back(k);
                        score+=((m+1)*(m+1)*(m+1)-m*m*m)*price[c-1][u%512];
                        if(score>3650*cap){break;}
                        u=q[u].next[c-1];
                    }
                    for(int k:path)mult[k]=0;
                    if(score>3650*cap&&d<D){
                        int w=(1<<(d+1))+(mask-(1<<d));
                        stack.push_back(w+(1<<(d-3)));stack.push_back(w);
                    }
                    else {assert(score<=3650*cap);win=max(win,make_tuple(score-3650*cap,int(root),mask));}
                }
            }
        }
        #pragma omp critical
        best=max(best,win);
    }
    int m=get<2>(best),d=31-__builtin_clz(m);
    cout<<"h "<<H<<" step "<<step<<" rows "<<count<<" length "<<weight<<" excess "<<get<0>(best)<<" pruning node root "<<get<1>(best)<<" precision "<<d<<" column "<<m-(1<<d)<<'\n';
    assert(get<0>(best)<=0); cout.flush();
    }
}
