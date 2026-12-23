// second.cpp : a second program for the lists of NOTE.md, section 6, written separately from passage.cpp.  C++17, Linux.
// Input: the lines of expected/cert_d20.txt or cert_d24.txt without comments.  For each line it derives the class of the word,
// repeats the search and compares live words, longest live word and largest cost.  --literal: only the comparison with
// rows written out letter by letter.  Memory: about 0.8 GB with 24 levels (0.3 GB while searching).
//   g++ -std=c++17 -O3 second.cpp -o second ;  grep -v '^#' ../expected/cert_d20.txt | ./second
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

#include <sys/mman.h>

// Incremental finite derivative, following the passage construction.
// Last run at each level: 0 empty, 1/2 first singleton,
// 3/4 later singleton, 5/6 double. Odd codes end in the letter 1.
struct Driver {
    array<unsigned char,32> last{};
    bool push(int letter) {
        for (auto &r:last) {
            if (!r) { r=letter; return true; }
            if ((r&1)==(letter&1)) {
                if (r>=5) return false;
                r=4+letter;
                letter=2; // double is now included in the derivative
            } else {
                bool interior=(r==3 || r==4);
                r=2+letter;
                if (!interior) return true;
                letter=1;
            }
        }
        abort(); // never accept a truncated derivative stack
    }
};


long long live=0, peak=0;
int longest=0;

struct Label {
    int seed=0, bits=0, k=0;
    int score(int state,int letter) const {
        if (seed && letter!=seed) return 0;
        int delta=(state & ((1<<k)-1)) ^ bits;
        return (delta==0) - (delta==(1<<(k-1)));
    }
};

Label label(string w) {
    vector<string> chain;
    while (w.size()>1) {
        chain.push_back(w);
        string v;
        for (size_t i=0,j; i<w.size(); i=j) {
            j=i+1;
            while(j<w.size() && w[j]==w[i]) ++j;
            if (j-i>2) abort();
            if(j-i==2 || (i && j<w.size())) v+=char('0'+j-i);
        }
        w=v;
    }
    Label tag;
    if (!w.empty()) tag.seed=w.front()-'0';
    size_t offset=0;
    while(!chain.empty()) {
        string child=chain.back();
        chain.pop_back();
        int skip=child[0]!=child[1];
        int colour=(child[0]-'1') ^ ((offset+skip)&1);
        tag.bits|=colour<<tag.k++;
        size_t pos=skip;
        for(size_t i=0;i<offset;++i) pos+=w.at(i)-'0';
        offset=pos;
        w=child;
    }
    return tag;
}

// For an input and the remaining expansion phases, store the whole
// excess in millionths, including all counted rows below this input.
struct Step { long long cost; int end; };
using Pair=array<Step,2>;
vector<Pair> machine;
void compile(Label tag,int rows,int direction,int levels,int price) {
    machine.assign(1,Pair{});
    for(int h=1;h<=levels;++h) {
        vector<Pair> layer(1<<h);
        for(int s=0;s<(1<<h);++s) {
            int t=s>>1, colour=s&1;
            long long running=0;
            for(int a=1;a<=2;++a) {
                Step z=machine[t][colour];
                t=z.end;
                running+=z.cost;
                if(h<=rows) running-=price;
                long long value=running;
                if(tag.k<=h && h<tag.k+rows)
                    value+=1000000LL*direction*tag.score(s,a);
                layer[s][a-1]={value,2*t+(1-colour)};
            }
        }
        machine.swap(layer);
    }
}

struct PStep { int32_t cost; int32_t end; };
struct PPair { PStep v[2]; };
PPair *packed=nullptr;
void pack() {
    size_t n=machine.size(), bytes=n*sizeof(PPair), align=size_t(1)<<21;
    bytes=(bytes+align-1)/align*align;
    free(packed);
    packed=static_cast<PPair*>(aligned_alloc(align,bytes));
    if(!packed) abort();
    madvise(packed,bytes,MADV_HUGEPAGE);
    for(size_t s=0;s<n;++s) for(int a=0;a<2;++a) {
        long long c=machine[s][a].cost;
        if(c>INT32_MAX || c<INT32_MIN) abort();
        packed[s].v[a]={int32_t(c),machine[s][a].end};
    }
    vector<Pair>().swap(machine);
}

void walk(int s,const Driver &driver,int n,long long value) {
    for(int a=0;a<2;++a) {
        PStep z=packed[s].v[a];
        long long cost=value+z.cost;
        if(cost<=0) continue;
        Driver child=driver;
        if(!child.push(a+1)) continue;
        if(n>=511) abort();
        ++live;
        longest=max(longest,n+1);
        peak=max(peak,cost);
        walk(z.end,child,n+1,cost);
    }
}

// Independently expand short towers, comparing real overlapping
// occurrences against the compiled counts up to the two ends.
int literal(const string &w,Label tag,int rows,int sign,int p) {
    string other=w;
    for (char &c:other) c=(c=='1'?'2':'1');
    int h=tag.k+rows-1;
    compile(tag,rows,sign,h,p);
    int worst=0;
    const string seed="1221121221221121122121121221121121221221";
    for(int j=0;j<12;++j) {
        int start=(j*7919)&((1<<h)-1);
        int end=start, state=start;
        long long price=0;
        for(char c:seed) {
            auto z=machine[state][c-'1'];
            state=z.end;
            price+=z.cost;
        }
        string row=seed;
        for(int layer=0;layer<h;++layer) {
            int colour=(start>>layer)&1;
            end^=int(row.size()&1)<<layer;
            string out;
            for(char c:row) {
                out.append(c-'0',char('1'+colour));
                colour^=1;
            }
            row.swap(out);
            if(layer<h-rows) continue;
            price+=1LL*p*int(row.size());
            for(size_t i=0;i+w.size()<=row.size();++i) {
                if(row.compare(i,w.size(),w)==0) price-=sign*1000000LL;
                if(row.compare(i,w.size(),other)==0) price+=sign*1000000LL;
            }
        }
        if(state!=end || price%1000000 || abs(price)>2000000LL*rows*tag.k) abort();
        worst=max(worst,int(abs(price)/1000000));
    }
    return worst;
}

int main(int argc,char **argv) {
    if(argc>2 || (argc==2 && string(argv[1])!="--literal")) return 2;
    string w;
    int rows,sign,d,p,expected_depth;
    long long expected_count,expected_peak;
    int cases=0,errors=0,worst=0;
    while(cin>>w>>rows>>sign>>d>>p>>expected_count>>expected_depth>>expected_peak) {
        if(w.size()<2 || w.size()>38 || w.find_first_not_of("12")!=string::npos ||
           (d!=20 && d!=24) || (rows!=1 && rows!=10 && rows!=12) || (sign!=1 && sign!=-1) || p<1 || p>1000000) return 2;
        Label tag=label(w);
        if(tag.k<3 || tag.k>6) return 2;
        worst=max(worst,literal(w,tag,rows,sign,p));
        ++cases;
        if(argc==2) continue;
        compile(tag,rows,sign,d,p);
        pack();
        peak=live=longest=0;
        for(int s=0;s<(1<<d);++s) walk(s,Driver{},0,0);
        bool ok=live==expected_count && longest==expected_depth && peak==expected_peak;
        errors+=!ok;
        cout<<w<<" "<<rows<<" "<<sign<<" "<<live<<" "<<longest<<" "<<peak<<(ok?" OK":" MISMATCH")<<endl;
    }
    cout<<cases<<" cases, largest literal endpoint error "<<worst<<endl;
    if(argc==1) cout<<errors<<" certificate differences"<<endl;
    return errors || !cin.eof();
}
