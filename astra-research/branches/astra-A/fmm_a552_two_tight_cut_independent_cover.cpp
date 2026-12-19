#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
using Basis=std::array<U,16>;
struct Elim{
 Basis B{},C{};
 bool put(U x,U c=0){for(unsigned k=0;k<16;k++)if(x>>k&1){
  if(B[k]){x^=B[k];c^=C[k];}else{B[k]=x;C[k]=c;return true;}
 }return false;}
 std::pair<U,U> remainder(U x)const{U c=0;for(unsigned k=0;k<16;k++)if((x>>k&1)&&B[k]){x^=B[k];c^=C[k];}return {x,c};}
};
bool rankone(U x){
 if(!x)return false;
 U r=0;
 for(unsigned i=0;i<4;i++){U y=(x>>(4*i))&15;if(!y)continue;if(r&&r!=y)return false;r=y;}
 return true;
}
std::vector<U> subspace(U a,U b){return {0,a,b,a^b};}
struct Output {std::set<std::set<U>> patterns;std::set<U> union0;};
Output run(int sample){
 std::array<U,6> S{};
 std::array<std::array<U,3>,3> y;
 std::array<int,3> w;
 if(sample==0){y={{{1,2,1},{0,4,0},{2,8,2}}};w={-1,0,2};}
 else{y={{{1,2,0},{1,4,0},{2,8,0}}};w={0,2,-1};}
 for(unsigned a=0;a<3;a++)for(unsigned inner=0;inner<2;inner++)for(unsigned j=0;j<3;j++)
  if(w[j]>=0)S[2*a+inner]^=y[a][j]<<(4*(w[j]+inner));
 Elim E;for(U s:S)assert(E.put(s));
 std::map<U,std::vector<U>> A;
 for(U x=1;x<65536;x++)if(rankone(x))A[E.remainder(x).first].push_back(x);
 unsigned totalatoms=0;for(auto &[g,v]:A)totalatoms+=v.size();assert(totalatoms==225);
 std::vector<U> Z;for(auto &[g,v]:A)if(g)Z.push_back(g);
 // Test grade dimensions 0,1 exhaustively independently of the rank-8 cover.
 unsigned possible[2]={0,0};
 for(int q=0;q<2;q++){
  const auto V=q?Z:std::vector<U>{0};
  for(U g:V){Elim F;unsigned n=0;
   for(U x:A[0])n+=F.put(x);
   if(q)for(U x:A[g])n+=F.put(x);
   possible[q]+=(n==unsigned(6+q));
  }
 }
 assert(!possible[0]&&!possible[1]);
 std::set<std::set<U>> foundspace;
 Output O;
 unsigned bases=0;
 for(unsigned i=0;i<Z.size();i++)for(unsigned j=i+1;j<Z.size();j++){
  U a=Z[i],b=Z[j];auto L=subspace(a,b);
  std::set<U> key(L.begin(),L.end());if(foundspace.count(key))continue;
  std::vector<U> V;Elim F;unsigned n=0;
  for(U g:L){auto p=A.find(g);if(p==A.end())continue;for(U x:p->second){V.push_back(x);n+=F.put(x);}}
  if(n<8)continue;
  assert(n==8&&V.size()==15);foundspace.insert(key);
  for(unsigned m=1;m<(1u<<V.size());m++)if(__builtin_popcount(m)==8){
   Elim G;unsigned n0=0;for(unsigned k=0;k<V.size();k++)if(m>>k&1)n0+=G.put(V[k],1u<<k);
   if(n0!=8)continue;
   std::set<U> p;
   for(unsigned k=0;k<V.size();k++)if(m>>k&1){
    U u=0;
    for(unsigned a0=0;a0<6;a0++){auto [r,h]=G.remainder(S[a0]);assert(!r);u|=(h>>k&1)<<a0;}
    assert(u&&p.insert(u).second);O.union0.insert(u);
   }
   O.patterns.insert(p);++bases;
  }
 }
 std::cout<<"cut "<<sample<<" rank6="<<possible[0]<<" rank7="<<possible[1]<<" rank8spaces="<<foundspace.size()<<" bases="<<bases<<" patterns="<<O.patterns.size()<<" union="<<O.union0.size()<<"\n";
 assert(foundspace.size()==1&&bases==729&&O.patterns.size()==729);
 return O;
}
int main(){
 auto A=run(0),B=run(1);unsigned m=20;std::array<unsigned,17> N{};
 for(auto &X:A.patterns)for(auto &Y:B.patterns){auto u=X;u.insert(Y.begin(),Y.end());m=std::min(m,unsigned(u.size()));N[u.size()]++;}
 std::cout<<"minimum_union "<<m<<"  histogram";for(unsigned i=0;i<N.size();i++)if(N[i])std::cout<<" "<<i<<":"<<N[i];std::cout<<"\n";assert(m==12);
}
