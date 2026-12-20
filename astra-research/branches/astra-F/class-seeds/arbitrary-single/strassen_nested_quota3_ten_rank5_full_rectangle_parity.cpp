// Exact augmented parity columns for q3,k10, rank-five exterior coefficient
// space, complete rectangle. At most one word of weight 2 or 3 in U.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
using U=uint32_t;using W=uint64_t;
unsigned rank(U m){std::array<unsigned,5>B{};unsigned r=0;for(U u=m;u;u&=u-1){unsigned x=__builtin_ctz(u);while(x){const unsigned t=31-__builtin_clz(x);if(B[t])x^=B[t];else{B[t]=x;++r;break;}}}return r;}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 std::vector<unsigned> X;for(unsigned i=1;i<32;i++)if(i&7)X.push_back(i);assert(X.size()==28);
 std::unordered_set<W> all;W nodes=0,nn=0,dup=0;
 auto rec=[&](auto &self,unsigned st,unsigned k,U m,unsigned count)->void{
  ++nodes;
  if(k==9 && !count && rank(m)==5)for(U p=m;p;p&=p-1){const auto j=__builtin_ctz(p);assert(all.insert(W(m)|(W(j)<<32)).second);++dup;}
  if(k==10){if(rank(m)==5){assert(all.insert(m).second);++nn;}return;}
  for(unsigned j=st;j+(k<9?8-k:0)<X.size();j++){
   const unsigned a=X[j];unsigned z=count;
   for(U q=m;q;q&=q-1){const unsigned b=__builtin_ctz(q),c=a^b;if(b<c&&(m>>c&1)&&++z>1)break;}
   if(z<=1)self(self,j+1,k+1,m|(U(1)<<a),z);
  }
 };rec(rec,0,0,0,0);
 std::cerr<<"enumeration nodes "<<nodes<<" distinct-label shapes "<<nn<<" one-duplicate shapes "<<dup<<'\n';
 const std::array<std::array<unsigned,5>,6>E{{{2,1,4,8,16},{1,4,2,8,16},{3,2,4,8,16},{1,2,4,16,8},{1,2,4,24,16},{9,2,4,8,16}}};
 std::array<std::array<unsigned,32>,6> A{};
 for(unsigned e=0;e<6;e++)for(unsigned j=0;j<32;j++)for(unsigned k=0;k<5;k++)if(j>>k&1)A[e][j]^=E[e][k];
 auto act=[&](W u,const std::array<unsigned,32>&K){U x=0;for(U p=(U)u;p;p&=p-1)x|=U(1)<<K[__builtin_ctz(p)];return W(x)|(W(K[u>>32])<<32);};
 std::vector<W> order(all.begin(),all.end());std::sort(order.begin(),order.end());unsigned groups=0;
 for(W r:order){
  if(!all.erase(r))continue;
  std::vector<W> Q{r};for(unsigned j=0;j<Q.size();j++)for(auto &a:A){W y=act(Q[j],a);if(all.erase(y))Q.push_back(y);}
  assert(64512%Q.size()==0);++groups;
  U m=r;const unsigned t=r>>32;
  std::vector<unsigned>L;for(U v=m;v;v&=v-1)L.push_back(__builtin_ctz(v));if(t)L.push_back(t);std::sort(L.begin(),L.end());assert(L.size()==10);
  unsigned w2=0,w3=0;for(unsigned i=0;i<10;i++)for(unsigned j=i+1;j<10;j++){w2+=L[i]==L[j];for(unsigned k=j+1;k<10;k++)w3+=!(L[i]^L[j]^L[k]);}
  assert(w2+w3<=1);
  std::cout<<Q.size()<<' '<<w2<<' '<<w3;for(auto u:L)std::cout<<' '<<u;std::cout<<'\n';
 }
 std::cerr<<"exact parabolic orbits "<<groups<<" covered "<<order.size()<<'\n';
}
