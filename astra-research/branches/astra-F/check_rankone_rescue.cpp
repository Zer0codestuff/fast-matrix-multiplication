#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
using U64=std::uint64_t;
int main(int argc,char**argv){
    if(argc!=2)return 1;
    std::ifstream in(argv[1],std::ios::binary);
    auto read=[&](auto &x){in.read(reinterpret_cast<char*>(&x),sizeof x);if(!in)std::exit(2);};
    char h[4];read(h);if(std::memcmp(h,"SLR1",4))return 3;
    unsigned n;read(n);if(n>100000)return 4;
    for(unsigned t=0;t<n;t++){
        unsigned id,side;U64 rhs;read(id);read(side);read(rhs);
        U64 tab[16][16];read(tab);
        U64 val[16]{};unsigned hits=0;std::uint64_t assignments=0;
        for(unsigned i=1;i<65536;i++){
            auto c=__builtin_ctz(i);
            for(int j=0;j<16;j++)val[j]^=tab[c][j];
            U64 p[64]{};unsigned repr[64]{},null[16]{},k=0;
            for(int j=0;j<16;j++){
                auto z=val[j];unsigned mask=1u<<j;
                while(z){
                    unsigned h=63-__builtin_clzll(z);
                    if(!p[h]){p[h]=z;repr[h]=mask;break;}
                    z^=p[h];mask^=repr[h];
                }
                if(!z)null[k++]=mask;
            }
            U64 z=rhs;unsigned b=0;
            while(z){
                auto h=63-__builtin_clzll(z);
                if(!p[h])break;
                z^=p[h];b^=repr[h];
            }
            if(!z){
                auto a=i^(i>>1);hits++;assignments+=1u<<k;
                std::cout<<"witness "<<id<<' '<<side<<' '<<a<<' '<<b<<' '<<k;
                for(unsigned j=0;j<k;j++)std::cout<<' '<<null[j];
                std::cout<<'\n';
            }
        }
        std::cout<<"count "<<id<<' '<<side<<' '<<hits<<' '<<assignments<<'\n';
    }
}
