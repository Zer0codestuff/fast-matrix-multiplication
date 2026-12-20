#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
using namespace std;
int main(){
    int n,d,e;if(!(cin>>n>>d>>e)||n>24||e>=16||d>32)return 3;
    array<array<uint16_t,32>,24> t{};
    for(int i=0;i<n;++i)for(int j=0;j<d;++j){int x;cin>>x;t[i][j]=x;}
    array<uint16_t,32> a{};uint32_t prev=0;
    uint64_t count[]={0,0,0,0,0};
    for(uint32_t q=1;q<(1u<<n);++q){
        uint32_t g=q^(q>>1);int k=__builtin_ctz(g^prev);prev=g;
        for(int i=0;i<d;++i)a[i]^=t[k][i];
        uint16_t u=0,v=0,w=0;unsigned rank=0;
        for(int i=0;i<d;++i){
            uint16_t x=a[i];if(!x)continue;
            if(!u){u=x;rank=1;continue;}
            if(x==u)continue;
            if(!v){v=x;rank=2;continue;}
            if(x==v||x==(u^v))continue;
            if(!w){w=x;rank=3;continue;}
            if(x!=w&&x!=(w^u)&&x!=(w^v)&&x!=(w^u^v)){rank=4;break;}
        }
        ++count[rank];if(rank<4)printf("%u %u\n",g,rank);
    }
    fprintf(stderr,"census %llu %llu %llu %llu %llu\n",(unsigned long long)count[0],(unsigned long long)count[1],(unsigned long long)count[2],(unsigned long long)count[3],(unsigned long long)count[4]);
}
