// Exact anchored low-weight-covariance isomorphism search in the 5D coefficient space.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint32_t;using W=uint64_t;
struct Lin{
 std::array<unsigned,9>A{},B{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;B[t]=y;r++;return true;}x^=A[t];y^=B[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=8;z>=0;z--)if(x>>z&1){x^=A[z];y^=B[z];}return {x,y};}
};
struct Code{std::array<std::vector<std::pair<unsigned,unsigned>>,5>C;};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);unsigned n;std::cin>>n;std::map<unsigned,Code> C0;
 for(unsigned k=0;k<n;k++){
  unsigned code,ell,r;std::cin>>code>>ell>>r;std::vector<std::pair<unsigned,unsigned>> S;
  for(unsigned j=0;j<r;j++){unsigned u,m;std::cin>>u>>m;assert(u&&u<512&&m<4);S.emplace_back(u,m);}
  Code c;Lin B;std::vector<unsigned> X{0};
  for(const auto &[z,m]:S)if(B.add(z,1<<B.r)){auto y=X;for(auto u:y)X.push_back(u^z);}
  assert(B.r==5&&B.get(ell)==std::make_pair(0u,1u));
  auto bestMap=[&](auto &self,Lin L)->void{
   if(L.r==5){B=L;return;}
   unsigned best=0;int qmax=-1;
   for(unsigned u:X)if(L.get(u).first){Lin M=L;M.add(u);int w=0;for(auto [v,t]:S)if(!M.get(v).first)w+=t==2?4:t==3?8:t==0?2:1;
    if(w>qmax){qmax=w;best=u;}}
   assert(best);L.add(best,1<<L.r);self(self,L);
  };Lin L;L.add(ell,1);bestMap(bestMap,L);
  for(auto [u,m]:S){auto [r,v]=B.get(u);assert(!r&&v);c.C[31-__builtin_clz(v)].emplace_back(v,m);}
  assert(C0.emplace(code,c).second);
 }
 std::map<std::array<unsigned,5>,bool> cache;unsigned code,ell,aa,bb,pp,i,j,g,h,k;W all=0,yes=0,nodes=0;
 while(std::cin>>i>>j>>g>>h>>k>>code>>ell>>aa>>bb>>pp){
  assert(0<ell&&ell<32);
  std::array<unsigned,5>K{code,ell,aa,bb,pp};auto f=cache.find(K);
  bool got=false;
  if(f!=cache.end())got=f->second;
  else{
   auto &C=C0.at(code).C;
   const std::array<U,4>M{aa,bb,pp,U(1)<<ell};
   std::array<unsigned,32>X{};
   auto rec=[&](auto &self,unsigned d,U span)->bool{
    ++nodes;if(d==5)return true;
    unsigned e=1<<d;U lp=~span;
    for(auto [v,t]:C[d])if(v==e)lp&=M[t];
    for(U p=lp;p;p&=p-1){const auto j=__builtin_ctz(p);bool ok=true;
     for(auto [v,t]:C[d])if(!(M[t]>>(X[v^e]^j)&1)){ok=false;break;}
     if(!ok)continue;
     auto z=span;for(unsigned i=0;i<e;i++){X[e+i]=X[i]^j;z|=U(1)<<X[e+i];}
     if(self(self,d+1,z))return true;
    }
    return false;
   };got=rec(rec,0,1);cache.emplace(K,got);
  }
  ++all;yes+=got;std::cout<<i<<' '<<j<<' '<<g<<' '<<h<<' '<<k<<' '<<code<<' '<<got<<'\n';
 }
 std::cerr<<"inputs "<<all<<" unique "<<cache.size()<<" positive "<<yes<<" nodes "<<nodes<<'\n';
}
