#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using U=uint32_t;using U64=uint64_t;
struct E{
 std::array<U,20>B{};
 bool put(U x){for(int k=19;k>=0;k--)if(x>>k&1){if(B[k])x^=B[k];else{B[k]=x;return true;}}return false;}
 U rem(U x){for(int k=19;k>=0;k--)if((x>>k&1)&&B[k])x^=B[k];return x;}
};
int main(){
 // The target selects the other representative of the rank-two relation, with transposed dyad orientation.
 const std::array<U,3>T0={1,2,4},T1={2,8,16};
 std::array<U,6>S{};
 for(U j=0;j<3;j++)for(U k=0;k<2;k++){
  for(U p=0;p<5;p++)if(T0[j]>>p&1)S[2*j+k]^=1u<<(4*p+k);
  for(U p=0;p<5;p++)if(T1[j]>>p&1)S[2*j+k]^=1u<<(4*p+2+k);
 }
 E F;for(U s:S)assert(F.put(s));
 auto comp=[&](U x){U r=0,m=0;x=F.rem(x);for(U k=0;k<20;k++)if(!F.B[k])r|=(x>>k&1)<<m++;assert(m==14);return r;};
 std::array<std::vector<U>,1<<14>P;
 // Enumerate each literal 4x5 matrix by row masks. Nonzero rows of rank-one binary matrices are identical.
 unsigned atoms=0;
 for(U x=1;x<(1u<<20);x++){
  U v=0;bool ok=true;for(U j=0;j<5;j++){
   U r=(x>>(4*j))&15;if(!r)continue;if(v&&r!=v){ok=false;break;}v=r;
  }
  if(ok){P[comp(x)].push_back(x);++atoms;}
 }
 assert(atoms==465);
 std::vector<U>G;for(U x=1;x<P.size();x++)if(!P[x].empty())G.push_back(x);
 unsigned maxrank=0;std::unordered_set<U64>C;
 for(U i=0;i<G.size();i++)for(U j=i+1;j<G.size();j++)for(U k=j+1;k<G.size();k++){
  U a=G[i],b=G[j],c=G[k];if((a^b)==c)continue;
  std::array<U,8>Z={0,a,b,c,a^b,a^c,b^c,a^b^c};
  unsigned n=0;for(U z:Z)n+=P[z].size();if(n<9)continue;
  std::sort(Z.begin(),Z.end());
  U64 h=Z[1]|(U64(Z[2])<<14)|(U64(Z[4])<<28);
  assert(Z[3]==(Z[1]^Z[2]));if(!C.insert(h).second)continue;
  E W;unsigned r=0;
  for(U v:Z)for(U x:P[v])r+=W.put(x);
  assert(r<9);maxrank=std::max(maxrank,r);
 }
 std::cout<<"grades "<<G.size()<<" qualified "<<C.size()<<" maximum_rect_atom_rank "<<maxrank<<" UNSAT\n";
 assert(G.size()==405&&C.size()==6006);
}
