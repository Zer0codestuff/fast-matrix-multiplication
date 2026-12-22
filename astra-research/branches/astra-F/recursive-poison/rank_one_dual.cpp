#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <cassert>
#include <algorithm>
#include <map>
using U=unsigned;
using S=uint64_t;
struct Kernel{
 std::array<U,16>b{};
 void add(U u){while(u){const unsigned t=31-__builtin_clz(u);if(!b[t]){b[t]=u;return;}u^=b[t];}}
 std::vector<U> basis()const{
  std::vector<U>L;
  for(unsigned j=0;j<16;j++)if(!b[j]){
   U u=1u<<j;
   for(unsigned k=j+1;k<16;k++)if(__builtin_parity(b[k]&u))u^=1u<<k;
   L.push_back(u);
  }
  return L;
 }
};
std::vector<U> all(const std::vector<U>& L){
 std::vector<U>V{0};
 for(auto u:L)for(unsigned j=0,k=V.size();j<k;j++)V.push_back(u^V[j]);
 return V;
}
int main(){
 unsigned len;
 while(std::cin>>len){
  assert(0<len&&len<=63);
  std::vector<std::array<U,3>>G(len);
  for(auto &t:G)for(auto &u:t)std::cin>>u;
  std::array<std::array<S,65536>,3>D{};
  for(U a=0;a<3;a++){
   for(U j=0;j<len;j++)for(U s=G[j][a];s;s&=s-1)D[a][1u<<__builtin_ctz(s)]|=S(1)<<j;
   for(U i=1;i<65536;i++)if(i&(i-1))D[a][i]=D[a][i&(i-1)]^D[a][i&-i];
  }
  U fa=0,fb=0,fc=0;S ncab=0,nab=0,nc=0,nhit=0,phit=0;
  // A(i,j) B(j,k) C(k,i).
  for(U a=1;a<65536;a++){
   Kernel B0,C0;
   for(S w=D[0][a];w;w&=w-1){
    const U t=__builtin_ctzll(w);B0.add(G[t][1]);C0.add(G[t][2]);
   }
   const auto B=B0.basis();if(B.empty()||C0.basis().empty())continue;++nab;
   for(U b:all(B))if(b){
    assert(!(D[0][a]&D[1][b]));
    auto C1=C0;
    for(S w=D[1][b];w;w&=w-1)C1.add(G[__builtin_ctzll(w)][2]);
    const auto C=C1.basis();if(C.empty())continue;++ncab;
    std::array<U,16>coef{};
    for(U i=0;i<4;i++)for(U j=0;j<4;j++)for(U k=0;k<4;k++)coef[4*k+i]+=((a>>(4*i+j))&(b>>(4*j+k)))&1;
    auto eval=[&](U u){U z=0;for(;u;u&=u-1)z+=coef[__builtin_ctz(u)];assert(!(z&1));return z&3;};
    U c=0;
    for(U v:C){++nc;if(eval(v)){c=v;++nhit;break;}}
    if(!c)for(U v:C){for(U w:C)if(w>v){++nc;if(eval(v^w)){c=v^w;++phit;break;}}if(c)break;}
    if(c){
     assert(!(D[2][c]&(D[0][a]|D[1][b]))&&eval(c)==2);
     if(!fa){fa=a;fb=b;fc=c;}
    }
   }
  }
  std::cout<<len<<' '<<nab<<' '<<ncab<<' '<<nc<<' '<<nhit<<' '<<phit<<' '<<fa<<' '<<fb<<' '<<fc<<'\n';
 }
}
