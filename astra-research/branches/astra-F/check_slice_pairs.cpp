#include <array>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <vector>
using U64=std::uint64_t;
constexpr int W=8, N=64*W;
struct Word {std::array<U64,W> a{};};
struct Table {std::array<Word,N> p{};};
struct Direction {unsigned mode=0,value=0;std::vector<Word> v;};
int largest(const Word &x){
    for(int k=W-1;k>=0;k--) if(x.a[k]) return 64*k+63-__builtin_clzll(x.a[k]);
    return -1;
}
void xors(Word &x,const Word &y,int high){for(int j=0;j<=high/64;j++)x.a[j]^=y.a[j];}
void put(Table &b,Word x){
    for(int i=largest(x);i>=0;i=largest(x)){
        if(!b.p[i].a[i/64]){b.p[i]=x;return;}
        xors(x,b.p[i],i);
    }
}
bool member(const Table &b,Word x){
    for(int i=largest(x);i>=0;i=largest(x)){
        if(!b.p[i].a[i/64])return false;
        xors(x,b.p[i],i);
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=2 && argc!=4)return 1;
    std::ifstream in(argv[1],std::ios::binary);
    auto read=[&](auto &x){in.read(reinterpret_cast<char*>(&x),sizeof x);if(!in)std::exit(2);};
    char h[4];read(h);if(std::memcmp(h,"SLP1",4))return 3;
    unsigned n,L;read(n);read(L);if(n!=N||L>1000)return 4;
    Word tgt;read(tgt);std::vector<Direction> d(L);
    for(auto &x:d){unsigned m;read(x.mode);read(x.value);read(m);if(x.mode>=3||m>512||!x.value)return 5;x.v.resize(m);for(auto &z:x.v)read(z);}
    unsigned begin=argc==4?std::stoul(argv[2]):0,end=argc==4?std::stoul(argv[3]):L;
    if(begin>end||end>L)return 6;
    std::array<unsigned long long,6> ct{},bad{};
    int idx[3][3]={{0,1,2},{1,3,4},{2,4,5}};
    for(unsigned i=begin;i<end;i++){
        Table pre;
        for(const auto &z:d[i].v)put(pre,z);
        for(unsigned j=i;j<L;j++){
            auto pp=idx[d[i].mode][d[j].mode];ct[pp]++;
            Table B=pre;
            for(const auto &z:d[j].v)put(B,z);
            if(member(B,tgt)){
                bad[pp]++;
                std::cout<<"survivor "<<i<<' '<<j<<' '<<d[i].mode<<' '<<d[i].value<<' '<<d[j].mode<<' '<<d[j].value<<'\n';
            }
        }
    }
    std::cout<<"counts";for(auto x:ct)std::cout<<' '<<x;std::cout<<'\n';
    std::cout<<"survivors";for(auto x:bad)std::cout<<' '<<x;std::cout<<'\n';
}
