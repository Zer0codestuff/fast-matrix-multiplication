// Exact 6D code embedding into safely upper-bounded low-matrix-rank covariance sets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
struct Lin {
 std::array<unsigned,10>P{},C{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);assert(t<P.size());if(!P[t]){P[t]=x;C[t]=y;++r;return true;}x^=P[t];y^=C[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=9;z>=0;z--)if(x>>z&1){x^=P[z];y^=C[z];}return {x,y};}
};
struct Code{
 unsigned id,m,tri,w2,w3,n;
 std::vector<unsigned> U,low,basis;
 std::array<std::vector<std::pair<unsigned,unsigned>>,6> constraints;
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);unsigned n;
 std::cin>>n;
 std::vector<Code>S(n);
 for(auto &X:S){
  std::cin>>X.id>>X.m>>X.tri>>X.w2>>X.w3>>X.n;
  X.U={0};
  for(unsigned j=0;j<6;j++){unsigned u;std::cin>>u;auto A=X.U;for(auto v:A)X.U.push_back(u^v);}
  for(unsigned j=0;j<X.n;j++){unsigned u;std::cin>>u;X.low.push_back(u);}
  Lin D;
  if(X.w2){X.basis.push_back(X.low[0]);D.add(X.low[0],1);}
  while(D.r<6){
   int best=-1;unsigned choice=0;
   for(unsigned u:X.U)if(D.get(u).first){
    Lin E=D;E.add(u);
    unsigned n=0;for(unsigned v:X.low)if(!E.get(v).first)++n;
    if(int(n)>best){best=n;choice=u;}
   }
   X.basis.push_back(choice);assert(D.add(choice,1<<D.r));
  }
  for(unsigned j=0;j<X.low.size();j++){
   const auto [residual,x]=D.get(X.low[j]);assert(!residual&&x&&x<64);
   X.constraints[31-__builtin_clz(x)].emplace_back(x,j<X.w2?2:j<X.w2+X.w3?3:4);
  }
 }
 std::array<uint64_t,6> lower{};
 for(unsigned k=0;k<6;k++)for(unsigned i=0;i<64;i++)if(!(i>>k&1))lower[k]|=uint64_t(1)<<i;
 std::map<std::array<uint64_t,3>,std::vector<std::pair<unsigned,bool>>> memo;
 unsigned i,w;uint64_t A,B,L;uint64_t total=0,yes=0,node=0,hits=0;
 while(std::cin>>i>>w>>A>>B>>L){
  const std::array<uint64_t,3> key{L,A,B};
  if(auto cache=memo.find(key);cache!=memo.end()){
   ++hits;total+=uint64_t(w)*cache->second.size();
   for(auto [id,v]:cache->second){std::cout<<i<<' '<<w<<' '<<id<<' '<<S[id].m<<' '<<v<<'\n';yes+=uint64_t(w)*v;}
   continue;
  }
  std::array<std::array<uint64_t,64>,3>T{};
  for(unsigned j=0;j<3;j++){
   T[j][0]=key[j];for(unsigned z=1;z<64;z++){const unsigned k=__builtin_ctz(z);const uint64_t u=T[j][z&(z-1)];T[j][z]=((u&lower[k])<<(1u<<k))|((u&~lower[k])>>(1u<<k));}
  }
  unsigned cases=0,possible=0;std::vector<std::pair<unsigned,bool>> values;
  for(const auto &X:S){
   if(X.w2>__builtin_popcountll(L) || X.w3>__builtin_popcountll(A)||X.n-X.w2-X.w3>__builtin_popcountll(B))continue;
   Lin Z;
   for(uint64_t u=L;u;u&=u-1)Z.add(__builtin_ctzll(u)); 
   if(Z.r<10-X.m)continue;
   ++cases;
   std::array<unsigned,64> dict{};
   auto rec=[&](auto &self,unsigned d,uint64_t span)->bool{
    ++node;
    const unsigned e=1u<<d;
    uint64_t can=~span;
    for(auto [q,k]:X.constraints[d]){can&=T[k-2][dict[q^e]];if(!can)return false;}
    if(d==5)return can!=0;
    for(uint64_t s=can;s;s&=s-1){
     const unsigned z=__builtin_ctzll(s);
     uint64_t next=span;
     for(unsigned j=0;j<e;j++){dict[e+j]=dict[j]^z;next|=uint64_t(1)<<dict[e+j];}
     if(self(self,d+1,next))return true;
    }
    return false;
   };
   const bool hit=rec(rec,0,1);
   std::cout<<i<<' '<<w<<' '<<X.id<<' '<<X.m<<' '<<hit<<'\n';
   possible+=hit;total+=w;yes+=w*hit;values.emplace_back(X.id,hit);
  }
  memo.emplace(key,std::move(values));
  std::cerr<<i<<" footprint weight "<<w<<" codes "<<cases<<" possible "<<possible<<'\n';
 }
 std::cerr<<"weighted code-geometry pairs "<<total<<" possible "<<yes<<" search nodes "<<node<<" cached geometries "<<hits<<'\n';
}
