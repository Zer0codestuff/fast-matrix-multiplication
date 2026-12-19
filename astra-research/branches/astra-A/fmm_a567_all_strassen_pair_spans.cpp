#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using U=uint32_t;using U64=uint64_t;
struct E{
 std::array<U,16>B{};
 bool put(U x){for(unsigned k=0;k<16;k++)if(x>>k&1){if(B[k])x^=B[k];else{B[k]=x;return true;}}return false;}
 U rem(U x){for(unsigned k=0;k<16;k++)if((x>>k&1)&&B[k])x^=B[k];return x;}
};
int main(){
 std::array<U,4>S{};
 for(U i=0;i<2;i++)for(U j=0;j<2;j++)for(U k=0;k<2;k++)S[2*i+j]^=1u<<((2*i+k)+4*(2*j+k));
 E F;for(U s:S)assert(F.put(s));
 std::array<std::vector<U>,1<<16>P;
 for(U u=1;u<16;u++)for(U w=1;w<16;w++){
  U x=0;for(U i=0;i<4;i++)if(w>>i&1)x|=u<<(4*i);P[F.rem(x)].push_back(x);
 }
 std::vector<U>G;for(U x=1;x<P.size();x++)if(!P[x].empty())G.push_back(x);
 std::unordered_set<U64>C;
 unsigned good=0;
 for(U i=0;i<G.size();i++)for(U j=i+1;j<G.size();j++)for(U k=j+1;k<G.size();k++){
  U a=G[i],b=G[j],c=G[k];if((a^b)==c)continue;
  std::array<U,8>Z={0,a,b,c,a^b,a^c,b^c,a^b^c};
  unsigned n=0;for(U z:Z)n+=P[z].size();if(n<7)continue;
  std::sort(Z.begin(),Z.end());
  U64 h=Z[1]|(U64(Z[2])<<16)|(U64(Z[4])<<32);
  assert(Z[3]==(Z[1]^Z[2]));if(!C.insert(h).second)continue;
  E W;unsigned r=0;
  for(U v:Z)for(U x:P[v])r+=W.put(x);
  assert(r<=7);
  if(r!=7)continue;
  ++good;std::cout<<"SPAN";
  for(U b:W.B)if(b)std::cout<<" "<<b;
  std::cout<<" ATOMS";
  for(U v:Z)for(U x:P[v])std::cout<<" "<<x;
  std::cout<<"\n";
 }
 std::cout<<"DONE "<<G.size()<<" "<<C.size()<<" "<<good<<"\n";
}
