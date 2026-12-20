#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint32_t;using W=uint64_t;
struct Lin {std::array<unsigned,10>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);assert(t<10);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=9;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
struct Code{std::array<std::vector<std::pair<unsigned,unsigned>>,5>C;Lin B;std::array<std::vector<std::pair<unsigned,unsigned>>,5>H;};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);

 std::array<std::array<unsigned,32>,32>P{};
 unsigned ne=0;
 for(unsigned u=1;u<32;u++)for(unsigned v=u+1;v<32;v++)if((u^v)>v){
  std::array<unsigned,3>A{u,v,u^v};
  for(unsigned a:A)for(unsigned b:A)if(a!=b)P[a][b]=ne;
  ++ne;
 }
 assert(ne==155);
 unsigned n;std::cin>>n;std::map<unsigned,Code>S;
 for(unsigned j=0;j<n;j++){
  unsigned id;std::cin>>id;Code C;
  std::array<unsigned,10>Q;for(unsigned &u:Q)std::cin>>u;
  std::vector<std::pair<unsigned,unsigned>>K;std::vector<unsigned> all{0};
  for(unsigned u=1;u<1024;u++){
   unsigned x=0;for(unsigned d=u;d;d&=d-1)x^=Q[__builtin_ctz(d)];if(x)continue;
   all.push_back(u);const unsigned w=__builtin_popcount(u);assert(w>=2);
   if(w<=7)K.emplace_back(w,u);
  }
  assert(all.size()==32);std::sort(K.begin(),K.end());
  if(!K.empty()&&K.front().first==2)assert(C.B.add(K.front().second,1));
  while(C.B.r<5){
   int best=-1;unsigned choice=0;
   for(unsigned u:all)if(C.B.get(u).first){
    auto D=C.B;D.add(u);unsigned cnt=0;
    for(auto [w,v]:K)if(!D.get(v).first)cnt+=8-w;
    if(int(cnt)>best){best=cnt;choice=u;}
   }
   assert(C.B.add(choice,1u<<C.B.r));
  }
  for(auto [w,u]:K){auto [r,v]=C.B.get(u);assert(!r&&v<32&&v);C.C[31-__builtin_clz(v)].emplace_back(v,w-2);}
  for(auto [m,u]:K)if(m==4)for(auto [n,v]:K)if(n==4&&u<v&&v<(u^v)&&__builtin_popcount(u^v)==4){
   auto [a,x]=C.B.get(u);
   auto [b,y]=C.B.get(v);
   assert(!a&&!b&&x&&y&&x!=y);
   C.H[31-__builtin_clz(x|y)].emplace_back(x,y);
  }
  S.emplace(id,C);
 }
 unsigned i,g,b,h,k,c,p,nd;W nodes=0,all=0,live=0;
 while(std::cin>>i>>g>>h>>k>>c>>p>>nd){
  const auto &X=S.at(c);std::array<U,6>M;
  for(U&u:M)std::cin>>u;
  std::array<W,3> Q;for(W &u:Q)std::cin>>u;
  std::array<U,5>forbid{};
  while(nd--){
   unsigned v;std::cin>>v;auto [r,x]=X.B.get(v);assert(!r&&x&&x<32&&p<32);
   forbid[31-__builtin_clz(x)]|=U(1)<<x;
  }
  std::array<unsigned,32>Y{};
  auto rec=[&](auto &self,unsigned d,U span)->bool{
   ++nodes;if(d==5)return true;
   const unsigned bit=1<<d;U options=~span;
   for(auto [u,w]:X.C[d])if(u==bit)options&=M[w];
   for(U S=options;S;S&=S-1){
    const unsigned y=__builtin_ctz(S);bool ok=true;
    for(auto [u,w]:X.C[d])if(!(M[w]>>(Y[u^bit]^y)&1)){ok=false;break;}
    if(!ok)continue;
    for(U t=forbid[d];t;t&=t-1)if((Y[__builtin_ctz(t)^bit]^y)==p){ok=false;break;}
    if(!ok)continue;
    for(auto [u,v]:X.H[d]){
     const unsigned a=Y[u&~bit]^((u&bit)?y:0),b=Y[v&~bit]^((v&bit)?y:0);
     assert(a&&b&&a!=b);
     const unsigned r=P[a][b];
     if(Q[r>>6]>>(r&63)&1){ok=false;break;}
    }
    if(!ok)continue;
    U z=span;
    for(unsigned u=0;u<bit;u++){Y[u^bit]=Y[u]^y;z|=U(1)<<Y[u^bit];}
    if(self(self,d+1,z))return true;
   }
   return false;
  };
  ++all;const bool yes=rec(rec,0,1);live+=yes;
  std::cout<<i<<' '<<g<<' '<<h<<' '<<k<<' '<<c<<' '<<yes<<'\n';
 }
 std::cerr<<"gauge/code candidates "<<all<<" possible "<<live<<" nodes "<<nodes<<'\n';
}
