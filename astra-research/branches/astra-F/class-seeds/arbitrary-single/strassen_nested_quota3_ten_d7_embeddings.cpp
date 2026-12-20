#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>
using U=uint16_t;using W=uint64_t;using X=__uint128_t;
unsigned ctz(X x){assert(x);return W(x)?__builtin_ctzll(W(x)):64+__builtin_ctzll(W(x>>64));}
unsigned cnt(X x){return __builtin_popcountll(W(x))+__builtin_popcountll(W(x>>64));}
X B(unsigned j){return X(1)<<j;}
struct Lin{std::array<U,10>A{},T{};unsigned r=0;
 bool add(U x,U y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<U,U>get(U x)const{U y=0;for(int z=9;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
struct Code{
 unsigned id,m,w2,w3,w4;
 std::vector<unsigned> low,V;
 std::array<std::vector<std::pair<unsigned,unsigned>>,7>cons;
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n;std::cin>>n;std::vector<Code>C(n);assert(n==28);
 for(auto &c:C){
  std::cin>>c.id>>c.m>>c.w2>>c.w3>>c.w4;unsigned r=0;c.V.push_back(0);
  Lin h;for(unsigned i=0;i<7;i++){unsigned a;std::cin>>a;assert(h.add(a));for(unsigned j=0,k=c.V.size();j<k;j++)c.V.push_back(a^c.V[j]);}
  unsigned nu=c.w2+c.w3+c.w4;for(unsigned i=0;i<nu;i++){unsigned a;std::cin>>a;c.low.push_back(a);assert(!h.get(a).first);}
  Lin D;if(c.w2)D.add(c.low[0],1);
  while(D.r<7){
   int best=-1;unsigned choice=0;
   for(unsigned u:c.V)if(D.get(u).first){
    auto E=D;E.add(u);
    int s=0;for(unsigned j=0;j<c.low.size();j++)if(!E.get(c.low[j]).first)s+=(j<c.w2?4:j<c.w2+c.w3?2:1);
    if(s>best){best=s;choice=u;}
   }
   assert(D.add(choice,1u<<D.r));
  }
  for(unsigned j=0;j<c.low.size();j++){
   const unsigned p=D.get(c.low[j]).second;assert(p);
   c.cons[31-__builtin_clz(p)].push_back({p,j<c.w2?0:j<c.w2+c.w3?1:2});
  }
 }
 std::array<X,7> lower{};
 for(unsigned k=0;k<7;k++)for(unsigned i=0;i<128;i++)if(!(i>>k&1))lower[k]|=B(i);
 unsigned i,extra,w,k2;W total=0,passes=0,nn=0,ff=0,phys=0;unsigned m;
 while(std::cin>>i>>extra>>w>>k2){
  std::array<X,3>M{};for(auto &u:M){W a,b;std::cin>>a>>b;u=X(a)|(X(b)<<64);}
  std::array<std::array<X,128>,3> T{};
  for(unsigned j=0;j<3;j++){
   T[j][0]=M[j];for(unsigned z=1;z<128;z++){const unsigned k=__builtin_ctz(z);const X u=T[j][z&(z-1)];T[j][z]=((u&lower[k])<<(1u<<k))|((u&~lower[k])>>(1u<<k));}
  }
  W mask=0;W visit=0;
  for(const auto &c:C){
   if(k2<10-c.m||c.w2>cnt(M[0])||c.w3>cnt(M[1])||c.w4>cnt(M[2]))continue;
   ++total;
   std::array<unsigned,128>F{};
   auto rec=[&](auto &self,unsigned d,X span)->bool{
    ++visit;
    const unsigned e=1u<<d;X can=~span;
    for(const auto &[z,m]:c.cons[d]){can&=T[m][F[z^e]];if(!can)return false;}
    if(d==6)return can!=0;
    for(X k=can;k;k&=k-1){
     const unsigned z=ctz(k);X n=span;
     for(unsigned j=0;j<e;j++){F[j^e]=F[j]^z;n|=B(F[j^e]);}
     if(self(self,d+1,n))return true;
    }
    return false;
   };
   if(rec(rec,0,1)){mask|=W(1)<<c.id;++passes;phys+=w;}
  }
  std::cout<<i<<' '<<extra<<' '<<w<<' '<<mask<<' '<<visit<<'\n';nn+=visit;ff+=!!mask;
 }
 std::cerr<<"tested code rows "<<total<<" passing "<<passes<<" weighted "<<phys<<" passing geometries/augmentations "<<ff<<" exact search nodes "<<nn<<'\n';
}
