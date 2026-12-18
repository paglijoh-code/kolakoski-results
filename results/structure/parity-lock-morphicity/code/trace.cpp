#include <iostream>
#include <cstdint>
using namespace std;
using I = int64_t;
I c[9]={1}, p[32], counts[32], finals;
I bound[32];
void visit(int k, I u, I v){
    // u = 2^k F_k(3/2), v = 2^k F'_k(3/2)
    counts[k]++;
    if(k==8){
        I b = u<0 ? -u : u;
        if(b>46) return;
        counts[9]++;
        if(v>-12000*b && v<12000*b) return;
        counts[10]++;
        for(int i=9;i<=24;i++){
            I t=0;
            for(int j=1;j<=8;j++) t-=c[j]*p[i-j];
            if(t<1 || t>bound[i]) return;
            p[i]=t;
        }
        finals++;
        for(int j=0;j<=8;j++) cout<<c[j]<<' ';
        cout<<'\n';
        return;
    }
    int i=k+1;
    I a=0;
    for(int j=1;j<i;j++) a-=c[j]*p[i-j];
    I lo=(a-1)%i;
    if(lo<0) lo+=i;
    for(I t=lo+1;t<=bound[i];t+=i){
        c[i]=(a-t)/i;
        p[i]=t;
        visit(i,3*u+(1LL<<i)*c[i],3*v+2*u);
    }
}
int main(){
    I e=1;
    for(int k=1;k<=24;k++){
        e*=3;
        bound[k]=(8*e*1002)/(1000*(1LL<<k));
    }
    visit(0,1,0);
    for(int i=0;i<=10;i++) cout<<counts[i]<<' ';
    cout<<"survivors "<<finals<<'\n';
}
