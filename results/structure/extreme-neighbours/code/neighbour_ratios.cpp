// Enumerate columns over {1,2}; first digit low, last digit zero.
// Pass the largest height as argument. Default 20, maximum 30.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct Tile { int end,n,d; };
struct Ratio {
    long long a=0,b=1;
    void add(long long x,long long y){ if(x*b>a*y) a=x,b=y; }
};
int main(int argc,char**argv){
    int H=argc>1?atoi(argv[1]):20;
    if(H<2||H>30)return 1;
    vector<Tile> v{{0,1,-1},{0,1,1}};
    puts("t f11 f22 R");
    for(int t=1;t<=H;t++){
        int m=1<<(t-1);
        // Only the tiles of 2 are needed at the last height.
        // Generate these in pairs without materialising the last table.
        auto next_tile = [&](int i, bool two) -> Tile {
            int c=i&1;
            Tile l=v[i];
            if(!two)return {2*l.end+1-c,l.n,l.d};
            Tile r=v[(2*l.end+c)&(m-1)];
            if(2*l.end+c>=m){ r.end^=m/2; r.d=-r.d; }
            return {2*r.end+1-c,l.n+r.n,l.d+r.d};
        };
        if(t<H){
            vector<Tile> w(2*m);
            for(int i=0;i<m;i++){
                w[2*i]=next_tile(i,false);
                w[2*i+1]=next_tile(i,true);
            }
            v.swap(w);
        }
        auto tile2 = [&](int i){return t<H ? v[2*i+1] : next_tile(i,true);};
        if(t==1)continue;
        Ratio f[2],p;
        for(int i=0;i<m;i++){
            Tile x=tile2(i);
            f[i&1].add(abs(x.d),x.n);
            // By reversal the neighbour has the bias at the complemented column.
            // Its last bit is one, hence negate the stored signed count.
            Tile y=tile2(m-1-i);
            if((long long)x.d*y.d<0){
                if((long long)abs(y.d)*x.n<(long long)abs(x.d)*y.n)x=y;
                p.add(abs(x.d),x.n);
            }
        }
        Ratio best=f[0];best.add(f[1].a,f[1].b);
        printf("%d %lld/%lld %lld/%lld ",t,f[0].a,f[0].b,f[1].a,f[1].b);
        if(best.a)printf("%lld/%lld\n",p.a*best.b,p.b*best.a);
        else puts("-");
        fflush(stdout);
    }
}
