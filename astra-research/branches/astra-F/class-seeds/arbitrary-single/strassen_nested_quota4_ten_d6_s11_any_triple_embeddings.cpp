#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using U=uint32_t;using W=uint64_t;
struct Lin {std::array<unsigned,10>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);assert(t<10);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=9;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
unsigned pairing(unsigned a,unsigned b){return __builtin_popcount(a&b)&1;}
using Face=std::pair<unsigned,std::vector<unsigned>>;
struct Code{
 std::array<std::vector<std::pair<unsigned,unsigned>>,6>C,S;
 Lin B;
 std::vector<Face> faces;
};
struct Native{
 std::array<unsigned,64> Wt{};
 std::vector<Face> faces;
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n;std::cin>>n;std::map<unsigned,Code>S;
 for(unsigned j=0;j<n;j++){
  unsigned id;std::cin>>id;Code C;
  std::array<unsigned,10>Q;for(unsigned &u:Q)std::cin>>u;
  std::vector<std::pair<unsigned,unsigned>>K;std::vector<unsigned> all{0};
  Lin B0;
  for(unsigned u=1;u<1024;u++){
   unsigned x=0;for(unsigned d=u;d;d&=d-1)x^=Q[__builtin_ctz(d)];if(x)continue;
   all.push_back(u);B0.add(u,1u<<B0.r);const unsigned w=__builtin_popcount(u);assert(w>=2);
   if(w<=7)K.emplace_back(w,u);
  }
  assert(all.size()==64&&B0.r==6);std::sort(K.begin(),K.end());
  if(!K.empty()&&K.front().first==2)assert(C.B.add(K.front().second,1));
  while(C.B.r<6){
   int best=-1;unsigned choice=0;
   for(unsigned u:all)if(C.B.get(u).first){
    auto D=C.B;D.add(u);unsigned cnt=0;
    for(auto [w,v]:K)if(!D.get(v).first)cnt+=8-w;
    if(int(cnt)>best){best=cnt;choice=u;}
   }
   assert(C.B.add(choice,1u<<C.B.r));
  }
  for(auto [w,u]:K){auto [r,v]=C.B.get(u);assert(!r&&v<64&&v);C.C[31-__builtin_clz(v)].emplace_back(v,w-2);}
  Lin Inv;
  for(unsigned u:all){
   const auto [b,w]=B0.get(u);const auto [d,v]=C.B.get(u);assert(!b&&!d);
   if(w&&(w&(w-1))==0)assert(Inv.add(v,w));
  }
  assert(Inv.r==6);
  unsigned nr;std::cin>>nr;
  std::array<unsigned,64> Dmax{};
  for(unsigned j=0;j<nr;j++){
   unsigned r,d;std::cin>>r>>d;std::vector<unsigned> X(r);for(auto &u:X)std::cin>>u;
   assert(r&&r<6&&d>r);
   for(unsigned &u:X){
    unsigned h=0;for(unsigned a=0;a<6;a++){
     const auto [res,v]=Inv.get(1<<a);assert(!res);h|=pairing(u,v)<<a;
    }
    u=h;
   }
   if(r==1){for(unsigned v=1;v<64;v++)if(pairing(v,X[0]))Dmax[v]=std::max(Dmax[v],d);}
   else C.faces.emplace_back(d,std::move(X));
  }
  for(unsigned u=1;u<64;u++)if(Dmax[u])C.S[31-__builtin_clz(u)].emplace_back(u,Dmax[u]);
  S.emplace(id,C);
 }
 std::map<unsigned,Native>P;
 unsigned ng;std::cin>>ng;for(unsigned i=0;i<ng;i++){
  unsigned k,n;std::cin>>k>>n;Native& N=P[k];
  for(unsigned &u:N.Wt)std::cin>>u;
  for(unsigned j=0;j<n;j++){
   unsigned r,d;std::cin>>r>>d;std::vector<unsigned> V(r);for(unsigned &u:V)std::cin>>u;
   assert(r&&r<6&&d>r);
   if(r>1)N.faces.emplace_back(d,std::move(V));
  }
 }
 std::array<W,6>lo{};
 for(unsigned k=0;k<6;k++)for(unsigned i=0;i<64;i++)if(!(i>>k&1))lo[k]|=W(1)<<i;
 unsigned i,g,nc;W nodes=0,all=0,live=0,cuts=0,tested=0;
 std::array<W,17>M{};
 while(std::cin>>i>>g>>M[0]>>M[1]>>M[2]>>M[3]>>M[4]>>M[5]>>nc){
  const auto& N=P.at(i);
  for(unsigned k=6;k<17;k++)M[k]=0;
  for(unsigned d=4;d<=10;d++){
   for(unsigned p=1;p<64;p++)if(N.Wt[p]>d)M[d+6]|=W(1)<<p;
  }
  // Also degree-one faces of deletion cardinality two or three.
  for(unsigned d=2;d<=3;d++)for(unsigned p=1;p<64;p++)if(N.Wt[p]>d)M[d+6]|=W(1)<<p;
  std::array<std::array<W,64>,17>T{};
  for(unsigned j=0;j<17;j++){
   T[j][0]=M[j];for(unsigned z=1;z<64;z++){const unsigned k=__builtin_ctz(z);const W u=T[j][z&(z-1)];T[j][z]=((u&lo[k])<<(1u<<k))|((u&~lo[k])>>(1u<<k));}
  }
  while(nc--){
   unsigned c;std::cin>>c;const auto &X=S.at(c);
   std::array<unsigned,64>Y{};
   auto rec=[&](auto &self,unsigned d,W span)->bool{
    ++nodes;if(d==6){
     ++tested;std::array<unsigned,64>I{};for(unsigned u=0;u<64;u++)I[Y[u]]=u;
     for(const auto &[z,R]:N.faces)for(const auto &[w,D]:X.faces)if(z<=w&&D.size()==R.size()){
      Lin M;
      for(unsigned a:R){unsigned b=0;for(unsigned j=0;j<D.size();j++)b|=pairing(D[j],I[a])<<j;M.add(b);}
      if(M.r==R.size()){++cuts;return false;}
     }
     return true;
    }
    const unsigned bit=1<<d;W options=~span;
    for(auto [u,w]:X.C[d]){options&=T[w][Y[u^bit]];if(!options)return false;}
    for(auto [u,w]:X.S[d]){options&=T[w+6][Y[u^bit]];if(!options)return false;}
    for(W S=options;S;S&=S-1){
     const unsigned y=__builtin_ctzll(S);W z=span;
     for(unsigned u=0;u<bit;u++){Y[u^bit]=Y[u]^y;z|=W(1)<<Y[u^bit];}
     if(self(self,d+1,z))return true;
    }
    return false;
   };
   ++all;const bool yes=rec(rec,0,1);live+=yes;
   std::cout<<i<<' '<<g<<' '<<c<<' '<<yes<<'\n';
  }
  if(i%100==0)std::cerr<<"at geometry "<<i<<" live "<<live<<" nodes "<<nodes<<'\n';
 }
 std::cerr<<"code/geometry candidates "<<all<<" possible "<<live<<" nodes "<<nodes<<" full tested "<<tested<<" shortening cuts rank>=2 "<<cuts<<'\n';
}
