#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
using U=std::uint64_t;
struct Row { std::array<U,4> a{}; bool rhs{}; };
inline int lead(const Row &r){for(int k=0;k<4;k++)if(r.a[k])return k*64+__builtin_ctzll(r.a[k]);return -1;}
inline void toggle(Row &x,const Row &y,int k=0){for(int i=k;i<4;i++)x.a[i]^=y.a[i];x.rhs^=y.rhs;}
int main(int argc,char **argv){
 if(argc!=2)return 1;
 std::ifstream in(argv[1],std::ios::binary);
 auto read=[&](auto &t){in.read(reinterpret_cast<char*>(&t),sizeof t);if(!in)std::exit(2);};
 char h[4];read(h);if(std::memcmp(h,"S1A1",4))return 3;
 unsigned n,mode;read(n);read(mode);if(n!=320 || mode>=3)return 4;
 std::array<U,5> rhs;read(rhs);
 std::array<std::array<Row,320>,16> E{};
 for(int i=0;i<16;i++)for(int j=0;j<256;j++){
  std::array<U,5> x;read(x);
  for(int m=0;m<320;m++)if((x[m/64]>>(m%64))&1)E[i][m].a[j/64]|=U(1)<<(j%64);
 }
 std::array<Row,320> R{};
 for(unsigned k=0;k<320;k++)R[k].rhs=(rhs[k/64]>>(k%64))&1;
 std::array<Row,256> piv;
 unsigned good=0,maxrows=0,minrows=320;
 for(unsigned i=1;i<65536;i++){
  const unsigned bit=__builtin_ctz(i),a=i^(i>>1);bool seen[256]{};
  for(unsigned j=0;j<320;j++)toggle(R[j],E[bit][j]);
  bool conflict=false;
  unsigned j=0;
  for(;j<320;j++){
   auto r=R[j];
   while(true){
    int p=lead(r);
    if(p<0){if(r.rhs)conflict=true;break;}
    if(!seen[p]){piv[p]=r;seen[p]=true;break;}
    toggle(r,piv[p],p/64);
   }
   if(conflict)break;
  }
  if(!conflict){++good;std::cout<<"slice-compatible "<<a<<"\n";}
  else {if(j+1>maxrows)maxrows=j+1;if(j+1<minrows)minrows=j+1;}
 }
 std::cout<<"mode "<<mode<<" tested 65535 compatible "<<good<<" contradictory prefix min "<<minrows<<" max "<<maxrows<<"\n";
}
