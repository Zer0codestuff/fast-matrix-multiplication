#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint32_t;using Z=uint64_t;
struct Elim{
 std::array<Z,36>B{};std::array<U,36>C{};
 bool add(Z x,U f=0){for(U k=0;k<36;k++)if(x>>k&1){if(B[k]){x^=B[k];f^=C[k];}else{B[k]=x;C[k]=f;return true;}}return false;}
 std::pair<Z,U> rem(Z x)const{U c=0;for(U k=0;k<36;k++)if((x>>k&1)&&B[k]){x^=B[k];c^=C[k];}return {x,c};}
};
U parity(U x){return __builtin_popcount(x)&1;}
Z dy(U u,U w){Z x=0;for(U j=0;j<6;j++)if(w>>j&1)x|=Z(u)<<(6*j);return x;}
Z emb(U x){Z s=0;for(U j=0;j<4;j++)s|=Z((x>>(4*j))&15)<<(2+6*(j+2));return s;}
U contract(Z x,U a,U b){
 U c=0,d=0;
 for(unsigned j=0;j<6;j++){U u=(x>>(6*j))&63;c|=parity(u&a)<<j;if(b>>j&1)d^=u;}
 return c|(d<<6);
}
struct Atom{U u,w;Z z;};
struct CaseResult{uint64_t geom=0,bases=0,gap=0,repeated=0,disjoint=0,comm=0;};
const std::vector<Atom> GHOST{};
Elim D,C;std::array<Z,9>A{};std::array<Z,4>E{};
unsigned rklabel(const std::array<U,6>&V,U m){
 Elim B;unsigned r=0;for(U j=0;j<6;j++)if(m>>j&1)r+=B.add(V[j]);return r;
}
bool foldpasses(U a,U b){
 Elim F;for(Z x:A)F.add(contract(x,a,b));
 for(Z c:E)if(F.rem(contract(c,a,b)).first)return false;
 return true;
}
bool u4passes(U a,U b){
 Elim F;auto rot=[&](Z x){return contract(x,a,0)|(Z(contract(x,b,0))<<6);};for(Z x:A)F.add(rot(x));
 for(Z c:E)if(F.rem(rot(c)).first)return false;
 return true;
}
CaseResult cover(U a,U b,U c){
 std::unordered_map<Z,std::vector<Atom>> H;
 for(U u=1;u<64;u++)if(!parity(u&a)&&!parity(u&b))for(U w=1;w<64;w++)if(!parity(w&c)){
  Z z=D.rem(dy(u,w)).first;Z g=C.rem(z).first;H[g].push_back({u,w,z});
 }
 std::vector<Z>G;for(auto &[g,P]:H)if(g)G.push_back(g);std::sort(G.begin(),G.end());
 CaseResult R;
 std::vector<Atom> origin=H[0];auto lookup=[&](Z z)->const std::vector<Atom>&{ auto it=H.find(z);return it==H.end()?GHOST:it->second;};
 for(U i=0;i<G.size();i++)for(U j=i+1;j<G.size();j++){
  Z x=G[i],y=G[j],h=x^y;if(h<y&&H.count(h))continue;
  const auto&X=lookup(x);const auto&Y=lookup(y);const auto&B=lookup(h);
  if(origin.size()+X.size()+Y.size()+B.size()<6)continue;
  std::vector<Atom> V=origin;V.insert(V.end(),X.begin(),X.end());V.insert(V.end(),Y.begin(),Y.end());V.insert(V.end(),B.begin(),B.end());
  Elim K;U n=0;for(auto p:V)n+=K.add(p.z);if(n<6)continue;assert(n==6);
  R.geom++;
  assert(V.size()<31);
  for(unsigned m=63;m<(1u<<V.size());){
   Elim F;std::array<Atom,6>P{};U rank=0,k=0;
   for(U q=m;q;q&=q-1){P[k]=V[__builtin_ctz(q)];rank+=F.add(P[k].z,1u<<k);k++;}
   assert(k==6);
   if(rank==6){
    R.bases++;std::array<U,6>Y{};
    for(U t=0;t<4;t++){
     auto [x,z]=F.rem(D.rem(E[t]).first);assert(!x);for(U q=z;q;q&=q-1)Y[__builtin_ctz(q)]|=1u<<t;
    }
    assert(std::all_of(Y.begin(),Y.end(),[](U y){return y!=0;}));
    U rep=0;for(auto v:Y)rep|=1u<<v;R.repeated+=(__builtin_popcount(rep)<6);
    if(!b&&c){
     U u=0,w=0,nu=0,nw=0;
     for(U t=1;t<64;t++){
      U x=0,y=0;for(U q=t;q;q&=q-1){auto p=P[__builtin_ctz(q)];x^=p.u;y^=p.w;}
      if(!x){u=t;nu++;}if(!y){w=t;nw++;}
     }
     assert(nu==1&&nw==1);
     if(u&w){if(std::min(rklabel(Y,u),rklabel(Y,w))<3)R.gap++;else R.comm++;}
     else R.disjoint++;
    }
   }
   unsigned low=m&-m,r=m+low;m=(((r^m)>>2)/low)|r;
  }
 }
 return R;
}
int main(){
 std::array<U,7>L={1,32,3855,17408,43690,49152,60942};
 A[0]=dy(1,1);A[1]=dy(2,2);for(U j=0;j<7;j++)A[j+2]=emb(L[j]);
 for(Z x:A)assert(D.add(x));
 E={dy(1,4)^dy(2,8),dy(1,16)^dy(2,32),dy(4,1)^dy(8,2),dy(16,1)^dy(32,2)};
 for(Z x:E)assert(C.add(D.rem(x).first));
 unsigned n4=0,n55=0;CaseResult sum;
 for(U r=1;r<8;r+=2)for(U s=1;s<8;s+=2){
  U a=0,b=0;for(U j=0;j<3;j++){a|=(r>>j&1)<<(2*j);b|=(s>>j&1)<<(2*j+1);}
  if(!u4passes(a,b))continue;++n4;
  auto y=cover(a,b,0);std::cout<<"U4 "<<a<<" "<<b<<" "<<y.geom<<" "<<y.bases<<"\n";assert(y.bases==0);
 }
 for(U a=1;a<64;a++)for(U b=1;b<64;b++)if(foldpasses(a,b)){
  ++n55;auto y=cover(a,0,b);std::cout<<"U5W5 "<<a<<" "<<b<<" "<<y.geom<<" "<<y.bases<<" "<<y.gap<<" "<<y.repeated<<" "<<y.disjoint<<" "<<y.comm<<"\n";
  sum.geom+=y.geom;sum.bases+=y.bases;sum.gap+=y.gap;sum.repeated+=y.repeated;sum.disjoint+=y.disjoint;sum.comm+=y.comm;
 }
 std::cout<<"DONE "<<n4<<" "<<n55<<" "<<sum.geom<<" "<<sum.bases<<" "<<sum.gap<<" "<<sum.repeated<<" "<<sum.disjoint<<" "<<sum.comm<<"\n";
 assert(n4==9&&n55==14&&!sum.gap&&!sum.repeated);
}
