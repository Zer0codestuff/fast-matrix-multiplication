// Exact distinct-label code embedding after concurrent rank-three tile exclusions.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;using W=uint64_t;
struct Lin{
 std::array<unsigned,9>A{},B{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;B[t]=y;r++;return true;}x^=A[t];y^=B[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=8;z>=0;z--)if(x>>z&1){x^=A[z];y^=B[z];}return {x,y};}
};
struct Code{std::array<std::vector<std::pair<unsigned,unsigned>>,5>C,J;std::array<std::vector<unsigned>,9> tri;};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);unsigned n;std::cin>>n;std::map<unsigned,Code> C0;
 for(unsigned k=0;k<n;k++){
  unsigned code,r;std::cin>>code>>r;std::vector<std::pair<unsigned,unsigned>> S;
  for(unsigned j=0;j<r;j++){unsigned u,m;std::cin>>u>>m;assert(u&&u<512&&m<2);S.emplace_back(u,m);}
  Code c;Lin B;std::vector<unsigned> X{0};
  for(const auto &[z,m]:S)if(B.add(z,1<<B.r)){auto y=X;for(auto u:y)X.push_back(u^z);}
  assert(B.r==5);
  std::vector<std::pair<unsigned,unsigned>> pairs;
  for(auto [u,m]:S)if(!m)for(auto [v,t]:S)if(!t&&u<v&&__builtin_popcount(u&v)==1)pairs.emplace_back(u,v);
  assert(!pairs.empty());
  auto bestMap=[&](auto &self,Lin L)->void{
   if(L.r==5){B=L;return;}
   unsigned best=0;int qmax=-1;
   for(unsigned u:X)if(L.get(u).first){Lin M=L;M.add(u);int w=0;for(auto [v,t]:S)if(!M.get(v).first)w+=t?1:3;for(auto [a,b]:pairs)if(!M.get(a).first&&!M.get(b).first)w+=2;
    if(w>qmax){qmax=w;best=u;}}
   assert(best);L.add(best,1<<L.r);self(self,L);
  };Lin L;bestMap(bestMap,L);
  for(auto [u,m]:S){auto [r,v]=B.get(u);assert(!r&&v);c.C[31-__builtin_clz(v)].emplace_back(v,m);if(!m)for(unsigned j=0;j<9;j++)if(u>>j&1)c.tri[j].push_back(v);}
  for(auto [u,v]:pairs){const auto a=B.get(u).second,b=B.get(v).second;c.J[31-__builtin_clz(a|b)].emplace_back(a,b);}
  assert(C0.emplace(code,c).second);
 }
 std::map<std::array<unsigned,35>,std::set<W>> cache;unsigned code,aa,bb,i,g,h,k,no;W all=0,yes=0,nodes=0;
 while(std::cin>>i>>g>>h>>k>>code>>aa>>bb>>no){
  std::array<U,32>P{};for(unsigned j=0;j<no;j++){unsigned p;std::cin>>p;const unsigned x=p/32,y=p%32;assert(0<x&&x<y&&y<32);P[x]|=U(1)<<y;P[y]|=U(1)<<x;}
  std::array<unsigned,35>K{code,aa,bb};for(unsigned h=0;h<32;h++)K[3+h]=P[h];auto f=cache.find(K);
  std::set<W> got;
  if(f!=cache.end())got=f->second;
  else{
   const auto &C=C0.at(code);
   const std::array<U,2>M{aa,bb};
   std::array<unsigned,32>X{};
   auto rec=[&](auto &self,unsigned d,U span)->bool{
    ++nodes;if(d==5){for(unsigned j=0;j<9;j++)if(C.tri[j].size()>=3){U m=0;for(auto u:C.tri[j])m|=U(1)<<X[u];got.insert((W(j)<<32)|m);}return false;}
    unsigned e=1<<d;U lp=~span;
    for(auto [v,t]:C.C[d])if(v==e)lp&=M[t];
    for(U p=lp;p;p&=p-1){const auto j=__builtin_ctz(p);bool ok=true;
     for(auto [v,t]:C.C[d])if(!(M[t]>>(X[v^e]^j)&1)){ok=false;break;}
     if(!ok)continue;
     for(auto [a,b]:C.J[d]){
      const unsigned u=X[a&(e-1)]^(a&e?j:0),v=X[b&(e-1)]^(b&e?j:0);
      if(P[u]>>v&1){ok=false;break;}
     }
     if(!ok)continue;
     auto z=span;for(unsigned i=0;i<e;i++){X[e+i]=X[i]^j;z|=U(1)<<X[e+i];}
     if(self(self,d+1,z))return true;
    }
    return false;
   };rec(rec,0,1);cache.emplace(K,got);
  }
  ++all;yes+=got.size();std::cout<<i<<' '<<g<<' '<<h<<' '<<k<<' '<<code;for(auto u:got)std::cout<<' '<<u;std::cout<<'\n';
 }
 std::cerr<<"inputs "<<all<<" unique "<<cache.size()<<" positive "<<yes<<" nodes "<<nodes<<'\n';
}
