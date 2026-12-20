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
struct Code{
 std::array<std::vector<std::pair<unsigned,unsigned>>,5>C;Lin B;
 std::vector<std::pair<unsigned,std::vector<unsigned>>> faces;
};
unsigned pairing(unsigned a,unsigned b){return __builtin_popcount(a&b)&1;}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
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
  unsigned nr;std::cin>>nr;
  for(unsigned j=0;j<nr;j++){
   unsigned r,d;std::cin>>r>>d;std::vector<unsigned> X(r);for(auto &u:X)std::cin>>u;
   assert(r&&r<5&&d>r);
   // Convert from catalogue's basis coordinates to the greedy formal basis above.
   Lin B0;for(unsigned x:all)B0.add(x,1<<B0.r);
   // The input catalogue basis is the same greedily increasing scan of ALL words.
   assert(B0.r==5);
   std::vector<unsigned> T0;
   for(unsigned p=1;p<1024;p++)if(C.B.get(p).first==0){
    auto [e,w]=B0.get(p);auto [f,v]=C.B.get(p);
    assert(!e&&!f);
    if(w&&(w&(w-1))==0){if(T0.size()<5)T0.resize(5);T0[__builtin_ctz(w)]=v;}
   }
   for(unsigned &u:X){
    unsigned z=0;for(unsigned a=0;a<5;a++)if(pairing(u,1u<<a))z|=1u<<a;
    assert(z==u); // explicit below: dual transform C-coordinate vector.
    std::array<unsigned,5>M{};
    for(unsigned a=0;a<5;a++){unsigned v=0;for(unsigned b=0;b<5;b++)if(T0[b]>>a&1)v|=1<<b;M[a]=v;}
    Lin F0;for(unsigned a=0;a<5;a++)assert(F0.add(T0[a],1<<a));
    unsigned h=0;for(unsigned a=0;a<5;a++){
     const auto [res,v]=F0.get(1<<a);assert(!res);h|=pairing(u,v)<<a;
    }
    u=h;
   }
   C.faces.emplace_back(d,std::move(X));
  }
  S.emplace(id,C);
 }
 using Face=std::pair<unsigned,std::vector<unsigned>>;
 std::map<unsigned,std::vector<Face>> P;
 unsigned ng;std::cin>>ng;for(unsigned i=0;i<ng;i++){
  unsigned k,n;std::cin>>k>>n;P[k];
  for(unsigned j=0;j<n;j++){
   unsigned r,d;std::cin>>r>>d;std::vector<unsigned> V(r);for(unsigned &u:V)std::cin>>u;
   assert(r&&r<5&&d>r);P[k].emplace_back(d,std::move(V));
  }
 }
 unsigned i,g,b,h,k,c,p,nd;W nodes=0,all=0,live=0,cuts=0,tested=0;
 while(std::cin>>i>>g>>h>>k>>c>>p>>nd){
  const auto &X=S.at(c);std::array<U,6>M;
  for(U&u:M)std::cin>>u;
  std::array<U,5>forbid{};
  while(nd--){
   unsigned v;std::cin>>v;auto [r,x]=X.B.get(v);assert(!r&&x&&x<32&&p<32);
   forbid[31-__builtin_clz(x)]|=U(1)<<x;
  }
  std::array<unsigned,32>Y{};
  auto rec=[&](auto &self,unsigned d,U span)->bool{
   ++nodes;if(d==5){
    ++tested;std::array<unsigned,32>I{};for(unsigned u=0;u<32;u++)I[Y[u]]=u;
    for(const auto &[z,R]:P.at(i))for(const auto &[w,D]:X.faces)if(z<=w&&D.size()==R.size()){
     Lin M;
     for(unsigned a:R){unsigned b=0;for(unsigned j=0;j<D.size();j++)b|=pairing(D[j],I[a])<<j;M.add(b);}
     if(M.r==R.size()){++cuts;return false;}
    }
    return true;
   }
   const unsigned bit=1<<d;U options=~span;
   for(auto [u,w]:X.C[d])if(u==bit)options&=M[w];
   for(U S=options;S;S&=S-1){
    const unsigned y=__builtin_ctz(S);bool ok=true;
    for(auto [u,w]:X.C[d])if(!(M[w]>>(Y[u^bit]^y)&1)){ok=false;break;}
    if(!ok)continue;
    for(U t=forbid[d];t;t&=t-1)if((Y[__builtin_ctz(t)^bit]^y)==p){ok=false;break;}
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
 std::cerr<<"gauge/code candidates "<<all<<" possible "<<live<<" nodes "<<nodes<<" full tested "<<tested<<" shortening cuts "<<cuts<<'\n';
}
