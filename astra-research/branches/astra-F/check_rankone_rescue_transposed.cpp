#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
using U64=std::uint64_t;
// Independent direction: enumerate the second vector, then eliminate actual
// equation rows in the first-vector variables rather than column space.
int main(int argc,char**argv){
    if(argc!=2)return 1;
    std::ifstream in(argv[1],std::ios::binary);
    auto read=[&](auto &x){in.read(reinterpret_cast<char*>(&x),sizeof x);if(!in)std::exit(2);};
    char h[4];read(h);if(std::memcmp(h,"SLR1",4))return 3;
    unsigned n;read(n);if(n>100000)return 4;
    for(unsigned t=0;t<n;t++){
        unsigned id,side;U64 rhs;read(id);read(side);read(rhs);
        U64 tab[16][16];read(tab);U64 val[16]{};
        unsigned hits=0,assignments=0;
        for(unsigned j=1;j<65536;j++){
            auto c=__builtin_ctz(j);
            for(int i=0;i<16;i++)val[i]^=tab[i][c];
            unsigned p[16]{},f[16]{},fc=0;bool ok=true;
            for(int i=0;i<64;i++){
                unsigned eq=(rhs>>i&1)<<16;
                for(int l=0;l<16;l++)eq|=unsigned((val[l]>>i)&1)<<l;
                while(eq&65535){
                    unsigned k=31-__builtin_clz(eq&65535);
                    if(!p[k]){p[k]=eq;break;}
                    eq^=p[k];
                }
                if(eq==65536){ok=false;break;}
            }
            if(!ok)continue;
            hits++;
            for(int i=0;i<16;i++)if(!p[i])f[fc++]=i;
            for(unsigned s=0;s<(1u<<fc);s++){
                unsigned a=65536;
                for(unsigned i=0;i<fc;i++)if(s>>i&1)a|=1u<<f[i];
                for(int i=0;i<16;i++)if(p[i]&&__builtin_parity(a&p[i]))a|=1u<<i;
                a&=65535;
                if(!a)return 5;
                auto b=j^(j>>1);
                std::cout<<id<<' '<<side<<' '<<a<<' '<<b<<'\n';
                assignments++;
            }
        }
        std::cerr<<"count "<<id<<' '<<side<<' '<<hits<<' '<<assignments<<'\n';
    }
}
