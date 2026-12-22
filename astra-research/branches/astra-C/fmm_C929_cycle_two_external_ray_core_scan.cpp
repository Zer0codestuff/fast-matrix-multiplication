#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
struct Z{uint64_t a,b;bool operator==(const Z&z)const{return a==z.a&&b==z.b;} Z operator^(const Z&z)const{return {a^z.a,b^z.b};}};
struct H{size_t operator()(const Z&z)const{return z.a*0x9E3779B97F4A7C15ULL ^ (z.b*0xBF58476D1CE4E5B9ULL);}};
struct R{Z v;uint32_t core;uint32_t extra;unsigned rt=0;uint32_t a,b;};
std::array<uint32_t,2> compute(int n,unsigned a,unsigned b,Z&z){
 z={0,0};uint32_t inside=0;
 uint32_t sa=0,sb=0;
 for(unsigned i=0;i<2*n;++i)if(a>>i&1){
  for(unsigned j=0;j<2*n;++j)if(b>>j&1){
   unsigned k=i*(2*n)+j,m=i/2,l=i%2;
   if(j==i)inside^=1u<<(2*m+l);
   else if(j==2*((m+1)%n)+l)inside^=1u<<(2*n+2*m+l);
   else{if(k<64)z.a^=1ull<<k;else z.b^=1ull<<(k-64);sa|=1u<<i;sb|=1u<<j;}
  }
 }
 if(!sa||!sb)return {0,0};
 uint32_t core=0;
 for(unsigned i=0;i<2*n;++i)if(sa>>i&1){
  unsigned m=i/2,l=i%2;
  if(sb>>i&1)core^=1u<<(2*m+l);
  if(sb>>(2*((m+1)%n)+l)&1)core^=1u<<(2*n+2*m+l);
 }
 return {core,inside^core};
}
int main(int argc,char**argv){
 int n=std::stoi(argv[1]);assert(n<=5);unsigned N=1u<<(2*n);
 std::unordered_map<Z,unsigned,H> dict;std::vector<R> all;
 for(unsigned a=1;a<N;++a)for(unsigned b=1;b<N;++b){
  Z z;auto D=compute(n,a,b,z);if(!D[1])continue;
  if(auto x=dict.find(z);x!=dict.end()){
   auto &r=all[x->second];assert(r.core==D[0]);r.extra|=D[1];r.rt++;
  }else{
   dict[z]=all.size();all.push_back({z,D[0],D[1],1,a,b});
  }
 }
 uint64_t triples=0,mixed=0,potential=0,maxTouch=0;const uint32_t even=0x55555555;
 for(unsigned i=0;i<all.size();++i)for(unsigned j=i+1;j<all.size();++j){
  auto k=dict.find(all[i].v^all[j].v);if(k==dict.end()||k->second<=j)continue;
  auto l=k->second;triples++;
  const auto core=all[i].core^all[j].core^all[l].core;
  if((core&even)&&(core&~even)){
   mixed++;
   auto P=core|all[i].extra|all[j].extra|all[l].extra;
   unsigned cnt=std::popcount(P);maxTouch=std::max<uint64_t>(cnt,maxTouch);
   if(cnt>=8){++potential;if(potential<=4)std::cout<<"candidate "<<all[i].a<<":"<<all[i].b<<","<<all[j].a<<":"<<all[j].b<<","<<all[l].a<<":"<<all[l].b<<" core="<<core<<" P="<<P<<"\n";}
  }
 }
 std::cout<<"n="<<n<<" nontrivial rays="<<all.size()<<" ray triples="<<triples<<" two-lane core="<<mixed<<" all touched≥8="<<potential<<" max mixed touch="<<maxTouch<<"\n";
}
