#include <iostream>
#include <cstdint>

using namespace std;
int main(){ int q; if(!(cin>>q))return 1; while(q--){
    int n,d;cin>>n>>d;
    if(n>2048||d>27)return 0;
    uint64_t V[28][32]={}, X[32]={};int l=(n+63)/64;int best=0;
    for(int i=0;i<l;i++){cin>>X[i];best+=__builtin_popcountll(X[i]);}
    for(int s=0;s<d;s++)for(int i=0;i<l;i++)cin>>V[s][i];
    uint32_t winner=0;
    for(uint32_t j=1;j<(1U<<d);j++){
        const auto row=V[__builtin_ctz(j)];
        int w=0;
        for(int i=0;i<l;i++){X[i]^=row[i];w+=__builtin_popcountll(X[i]);}
        if(w<best){best=w;winner=j^(j>>1);}
    }
    cout<<best<<' '<<winner<<'\n'<<flush;
}}
