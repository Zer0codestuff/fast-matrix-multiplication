#include "strassen_nested_quota5_rank4_pencil.hpp"
#include <cassert>
#include <iostream>
#include <random>
#include <vector>
int main(){
 using namespace p4;
 std::mt19937_64 g(12034);
 auto brute=[](W a){W t=0;for(unsigned i=0;i<8;i++)for(unsigned j=0;j<8;j++)if(a>>(8*i+j)&1)t|=W(1)<<(8*j+i);return t;};
 for(unsigned i=0;i<10000;i++){auto a=g();assert(tr(a)==brute(a));}
 auto two=[&](){return dy(g()&255,g()&255)^dy(g()&255,g()&255);};
 unsigned n=0;
 for(unsigned i=0;i<10000;i++){
  const W a=two(),b=two(),c=two(),m=a^c,p=b^c;
  assert(possible(T(m),T(p),true));n+=rank(m)==4&&rank(p)==4;
 }
 assert(possible(T(0),T(dy(1,1)^dy(2,2)^dy(4,4)^dy(8,8)),true));
 // Explicit all 4×4 rank≤2 atoms; test equivalence for fully tight samples.
 std::vector<W>L;
 auto lift=[](unsigned u){W t=0;for(unsigned i=0;i<4;i++)t|=W(u>>(4*i)&15)<<(8*i);return t;};
 for(unsigned i=0;i<65536;i++)if(rank(lift(i))<=2)L.push_back(lift(i));
 unsigned good=0,bad=0;
 for(unsigned j=0;j<1200;j++){
  const W a=lift(g()&65535), b=lift(g()&65535);if(rank(a)!=4||rank(b)!=4)continue;
  const bool want=std::any_of(L.begin(),L.end(),[&](W c){return rank(a^c)<=2&&rank(b^c)<=2;});
  const bool got=tight(a,b,tr(a),tr(b),true);assert(got==want);
  good+=want;bad+=!want;
 }
 unsigned gn=0,bn=0;
 const W m=dy(1,1)^dy(2,2)^dy(4,4)^dy(8,8);
 for(unsigned j=0;j<32768;j++){
  const W n=lift(g()&65535)<<18;
  if(rank(n)!=4)continue;
  bool want=false;for(unsigned i=0;i<16;i++){
   W c=0;for(unsigned k=0;k<4;k++)if(i>>k&1)c^=dy(4<<(k>>1),4<<(k&1));
   if(rank(m^c)<=2&&rank(n^c)<=2){want=true;break;}
  }
  assert(tight(m,n,tr(m),tr(n),true)==want);
  gn+=want;bn+=!want;
 }
 assert(gn>200&&bn>200);
 std::cout<<"intersection-two exact passes/rejections "<<gn<<' '<<bn<<'\n';
 std::cout<<"10000 transpose checks, 10000 valid random pencils, "<<n<<" rank-tight, 4x4 brute equivalence good/bad "<<good<<' '<<bad<<'\n';
}
