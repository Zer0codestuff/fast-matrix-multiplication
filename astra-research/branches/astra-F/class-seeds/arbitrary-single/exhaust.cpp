#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
using U=std::uint64_t;
struct Word { std::array<U,5> w{}; };
inline int high(const Word &v){for(int k=4;k>=0;k--)if(v.w[k])return 64*k+63-__builtin_clzll(v.w[k]);return -1;}
inline void toggle(Word &x,const Word &y){for(int k=0;k<5;k++)x.w[k]^=y.w[k];}
inline void toggle(Word &x,const Word &y,int h){for(int k=0;k<=h/64;k++)x.w[k]^=y.w[k];}
int main(int argc,char **argv){
 if(argc!=2)return 1;
 std::ifstream in(argv[1],std::ios::binary);
 auto read=[&](auto &t){in.read(reinterpret_cast<char*>(&t),sizeof t);if(!in)std::exit(2);};
 char h[4];read(h);if(std::memcmp(h,"S1A1",4))return 3;
 unsigned n,mode;read(n);read(mode);if(n!=320 || mode>=3)return 4;
 Word d;read(d);std::array<std::array<Word,256>,16> E;read(E);
 std::array<Word,256> C{};std::array<unsigned,257> histogram{};unsigned good=0;
 std::array<Word,320> R;
 for(unsigned i=1;i<65536;i++){
  unsigned k=__builtin_ctz(i),a=i^(i>>1);bool seen[320]{};unsigned r=0;
  for(unsigned j=0;j<256;j++){
   toggle(C[j],E[k][j]);auto z=C[j];
   for(int p=high(z);p>=0;p=high(z)){
    if(!seen[p]){R[p]=z;seen[p]=true;++r;break;}
    toggle(z,R[p],p);
   }
  }
  histogram[r]++;
  auto v=d;
  for(int p=high(v);p>=0;p=high(v)){
   if(!seen[p])break;
   toggle(v,R[p],p);
  }
  if(high(v)<0){good++;std::cout<<"slice-compatible "<<a<<" dimension "<<r<<"\n";}
 }
 std::cout<<"mode "<<mode<<" tested 65535 compatible "<<good<<" dimensions";
 for(unsigned i=0;i<257;i++)if(histogram[i])std::cout<<" "<<i<<":"<<histogram[i];
 std::cout<<"\n";
}
