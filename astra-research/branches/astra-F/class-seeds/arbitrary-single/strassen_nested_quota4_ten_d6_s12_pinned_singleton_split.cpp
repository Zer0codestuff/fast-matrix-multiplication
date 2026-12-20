#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<U,16>A{},T{};unsigned r=0;
 bool add(U x,U y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<U,U> get(U x)const{U y=0;for(int z=15;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
using B7=std::array<U,7>;using G7=std::array<W,7>;using Matrix=std::array<U,16>;using Atom=std::pair<U,U>;
struct Row{B7 v;G7 m;};
struct Query{unsigned p,t;Atom a,b;G7 g;W A3;};
struct Test{unsigned q,g,c;std::vector<unsigned>md;std::vector<Query>R;};
std::array<unsigned,7>A,B;
Matrix embed(const B7 &m){Matrix X{};for(unsigned e=0;e<7;e++)for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)if(m[e]>>(4*i+j)&1)for(unsigned b=0;b<4;b++)if(A[e]>>b&1)X[4*i+b]^=B[e]<<(4*j);return X;}
void toggle(Matrix&X,Atom p){for(unsigned e=0;e<16;e++)if(p.first>>e&1)X[e]^=p.second;}
std::pair<unsigned,std::vector<std::pair<Atom,Atom>>> split(const Matrix&M){
 Lin K;std::vector<U> U0;std::array<U,16>Cols{};
 for(unsigned j=0;j<16;j++){
  for(unsigned i=0;i<16;i++)if(M[i]>>j&1)Cols[j]|=1<<i;
  if(K.add(Cols[j],1<<K.r)){U0.push_back(Cols[j]);if(K.r==3)return {3,{}};}
 }
 if(K.r<2)return {K.r,{}};
 std::array<U,4>C{};
 for(unsigned x=0;x<4;x++)C[x]=(x&1?U0[0]:0)^(x&2?U0[1]:0);
 std::vector<std::pair<Atom,Atom>>res;
 for(unsigned i=1;i<4;i++)for(unsigned j=i+1;j<4;j++){
  U b=0,c=0;for(unsigned v=0;v<16;v++){
   auto [r,k]=K.get(Cols[v]);assert(!r);
   if(k==i||k==(i^j))b|=1u<<v;
   if(k==j||k==(i^j))c|=1u<<v;
  }
  assert(b&&c&&b!=c);
  Matrix X{};toggle(X,{C[i],b});toggle(X,{C[j],c});assert(X==M);
  res.push_back({{C[i],b},{C[j],c}});
 }
 assert(res.size()==3);return {2,res};
}
int main(int argc,char **argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);assert(argc==3);
 for(unsigned i=0;i<7;i++){unsigned c;std::cin>>A[i]>>B[i]>>c;}
 unsigned ng;std::cin>>ng;assert(ng==36);
 std::array<W,65536> all{};
 for(unsigned g=0;g<ng;g++){
  std::array<U,7>M;for(auto &u:M){unsigned a,b,c;std::cin>>a>>b>>c;u=rc3::mat(a,b);}
  for(unsigned s=0;s<128;s++){U x=0;for(unsigned j=0;j<7;j++)if(s>>j&1)x^=M[j];all[x]|=W(1)<<g;}
 }
 Lin outer;for(unsigned i=0;i<7;i++)assert(outer.add(rc3::mat(A[i],B[i]),1<<i));
 auto out=[&](Atom t,G7&V){
  B7 P{};
  for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
   auto [r,w]=outer.get(rc3::mat(t.first>>(4*i)&15,t.second>>(4*j)&15));if(r)return true;
   for(unsigned e=0;e<7;e++)if(w>>e&1)P[e]|=1<<(4*i+j);
  }
  unsigned e=0;while(e<7&&!P[e])++e;assert(e<7);
  for(unsigned x=e+1;x<7;x++)assert(!P[x]);
  V[e]&=~all[P[e]];return V[e]!=0;
 };
 std::vector<Test>T;std::map<std::pair<unsigned,unsigned>,std::vector<Row>> bank;
 std::ifstream I(argv[1]);unsigned q,g,c,n;assert(I);
 while(I>>q>>g>>c>>n){
  Test X{q,g,c};assert(n==1||n==2);
  for(unsigned j=0;j<n;j++){unsigned m;I>>m;X.md.push_back(m);}
  unsigned nf;I>>nf;assert(nf);
  for(unsigned j=0;j<nf;j++){
   Query a;I>>a.p>>a.t>>a.a.first>>a.a.second>>a.b.first>>a.b.second;
   for(W &u:a.g)I>>u;I>>a.A3;
   assert(a.p&&a.t&&a.p!=a.t&&a.a.first&&a.a.second&&a.b.first&&a.b.second);
   X.R.push_back(a);bank[{q,a.t}];
  }
  T.push_back(std::move(X));
 }
 std::ifstream S(argv[2]);unsigned t,r;Row X;W inputs=0,used=0;
 while(S>>q>>t>>r){
  for(U&u:X.v)S>>u;for(W &u:X.m)S>>u;
  ++inputs;if(auto it=bank.find({q,t});it!=bank.end()){it->second.push_back(X);++used;}
 }
 assert(inputs==1394820);
 unsigned slot=0;W checks=0,common=0,rank1=0,rank2=0,ncent=0,nonzero=0;
 for(auto &T0:T){
  const auto &[q,g,c,md,R]=T0;
  G7 gate;gate.fill((W(1)<<36)-1);gate[0]=W(1)<<((g&63)-1);
  for(unsigned j=0;j<md.size();j++){
   const unsigned e=rc3::Lines[md[j]][1],f=rc3::Lines[md[j]][2];
   gate[e]=W(1)<<((g>>(6*(2*j+1))&63)-1);gate[f]=W(1)<<((g>>(6*(2*j+2))&63)-1);
  }
  for(const auto &[p,t,P,Q,G,A3]:R){
   const auto &V=bank.at({q,t});std::set<std::tuple<Atom,Atom,G7>> Y;
   for(const auto &z:V){
    ++checks;G7 v;bool ok=true;
    for(unsigned e=0;e<7;e++){v[e]=G[e]&gate[e]&z.m[e];if(!v[e]){ok=false;break;}}
    if(!ok)continue;
    ++common;Matrix M=embed(z.v);toggle(M,P);
    auto [k,L]=split(M);
    if(k<2){++rank1;continue;}
    if(k!=2)continue;
    ++rank2;
    for(const auto &[a,b]:L){
     if(a==P||a==Q||b==P||b==Q)continue;
     auto w=v;if(!out(a,w)||!out(b,w))continue;
     Y.emplace(a,b,w);Y.emplace(b,a,w);
    }
   }
   for(const auto &[a,b,w]:Y){
    std::cout<<"center "<<slot<<' '<<q<<' '<<g<<' '<<c<<' '<<p<<' '<<t<<' '<<a.first<<' '<<a.second<<' '<<b.first<<' '<<b.second<<' '<<A3;
    for(W u:w)std::cout<<' '<<u;std::cout<<'\n';
   }
   ncent+=Y.size();nonzero+=!Y.empty();
   std::cout<<"query "<<slot<<' '<<q<<' '<<g<<' '<<c<<' '<<p<<' '<<t<<' '<<Y.size()<<'\n';
   ++slot;
  }
 }
 std::cerr<<"bank inputs "<<inputs<<" used "<<used<<" complete queries "<<slot<<" candidate checks "<<checks<<" same gauge "<<common<<" rank at most one "<<rank1<<" rank two "<<rank2<<" centers "<<ncent<<" nonempty queries "<<nonzero<<'\n';
}
