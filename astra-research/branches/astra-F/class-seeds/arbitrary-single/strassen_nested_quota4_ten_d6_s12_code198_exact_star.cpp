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

 struct Case {unsigned q,g;Atom P;W M;};
 std::vector<Case>T;
 std::map<unsigned,std::vector<Row>> bank;
 std::ifstream I(argv[1]);unsigned q,g,a,b;W mask;assert(I);
 while(I>>q>>g>>a>>b>>mask){
  assert(q==253&&a&&b&&mask);
  T.push_back({q,g,{U(a),U(b)},mask});
  for(W u=mask;u;u&=u-1)bank[__builtin_ctzll(u)];
 }
 assert(T.size()==632);
 std::ifstream S(argv[2]);unsigned t,r;Row X;W inputs=0,used=0;
 while(S>>q>>t>>r){
  for(U&u:X.v)S>>u;for(W &u:X.m)S>>u;
  ++inputs;if(q==253)if(auto it=bank.find(t);it!=bank.end()){it->second.push_back(X);++used;}
 }
 assert(inputs==1394820);
 struct Edge {unsigned t;Atom a,b;G7 m;auto operator<=>(const Edge&)const=default;};
 struct Diff {B7 X;};
 struct Red {std::array<U,16> U0;B7 W0;};
 std::map<Atom,Red> R;
 auto reduce=[&](Atom a)->const Red&{
  if(auto it=R.find(a);it!=R.end())return it->second;
  Red V{};
  for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
   auto [r,t]=outer.get(rc3::mat(a.first>>(4*i)&15,a.second>>(4*j)&15));V.U0[4*i+j]=r;
   for(unsigned e=0;e<7;e++)if(t>>e&1)V.W0[e]|=1<<(4*i+j);
  }
  return R.emplace(a,V).first->second;
 };
 auto distinct=[&](Atom a,Atom b,const G7&G,std::vector<Diff>&D)->bool{
  if(a==b)return false;
  const auto &X=reduce(a),&Y=reduce(b);
  if(X.U0!=Y.U0)return true;
  Diff J;bool ok=false;
  for(unsigned e=0;e<7;e++){J.X[e]=X.W0[e]^Y.W0[e];ok|=bool(G[e]&~all[J.X[e]]);}
  if(ok)D.push_back(J);return ok;
 };
 auto gauge=[&](const G7&G,const std::vector<Diff>&D)->bool{
  assert(D.size()<32);
  std::array<std::set<unsigned>,7> M;
  for(unsigned e=0;e<7;e++)for(W w=G[e];w;w&=w-1){
   const unsigned t=__builtin_ctzll(w);unsigned k=0;
   for(unsigned j=0;j<D.size();j++)if(!(all[D[j].X[e]]>>t&1))k|=1u<<j;
   M[e].insert(k);
  }
  std::vector<unsigned> V{0};
  for(unsigned e=0;e<7;e++){
   std::set<unsigned> Y;for(unsigned x:V)for(unsigned y:M[e])Y.insert(x|y);
   V.assign(Y.begin(),Y.end());
  }
  return !V.empty()&&V.back()==(1u<<D.size())-1;
 };
 unsigned trial=0;W checks=0,common=0,rank2=0,nEd=0,trips=0,full=0;std::array<W,7> rankhist{};
 for(const auto &[q,g,P,M]:T){
  G7 gate;gate.fill((W(1)<<36)-1);gate[0]=W(1)<<((g&63)-1);
  gate[4]=W(1)<<((g>>6&63)-1);gate[6]=W(1)<<((g>>12&63)-1);
  std::set<Edge> E;
  for(W u=M;u;u&=u-1){
   const unsigned t=__builtin_ctzll(u);const auto &V=bank.at(t);
   for(const auto &z:V){
    ++checks;G7 v;bool ok=true;
    for(unsigned e=0;e<7;e++){v[e]=gate[e]&z.m[e];if(!v[e]){ok=false;break;}}
    if(!ok)continue;
    ++common;Matrix M=embed(z.v);toggle(M,P);
    auto [k,L]=split(M);
    if(k!=2)continue;++rank2;
    for(const auto &[a,b]:L){
     if(a.first==P.first||a.second==P.second||b.first==P.first||b.second==P.second)continue;
     auto w=v;if(!out(a,w)||!out(b,w))continue;
     E.insert(Edge{t,std::min(a,b),std::max(a,b),w});
    }
   }
  }
  Lin D;for(const auto &e:E)D.add(e.t);++rankhist[D.r];nEd+=E.size();
  unsigned yes=0;
  if(D.r>=3){
   std::vector<Edge>L(E.begin(),E.end());
   for(unsigned i=0;i<L.size();i++)for(unsigned j=i+1;j<L.size();j++)for(unsigned k=j+1;k<L.size();k++){
    const auto &x=L[i],&y=L[j],&z=L[k];
    Lin D;D.add(x.t);D.add(y.t);D.add(z.t);if(D.r!=3)continue;
    G7 V;bool ok=true;for(unsigned e=0;e<7;e++){V[e]=x.m[e]&y.m[e]&z.m[e];if(!V[e]){ok=false;break;}}
    if(!ok)continue;++trips;
    const std::array<Atom,6> A{x.a,x.b,y.a,y.b,z.a,z.b};std::vector<Diff> C;
    for(unsigned i=0;i<6&&ok;i++)for(unsigned j=i+1;j<6&&ok;j++)if(i/2!=j/2)ok=distinct(A[i],A[j],V,C);
    if(!ok||!gauge(V,C))continue;
    ++yes;++full;
    std::cout<<"match "<<trial<<' '<<q<<' '<<g<<' '<<P.first<<' '<<P.second<<' '<<x.t<<' '<<y.t<<' '<<z.t;
    for(auto a:A)std::cout<<' '<<a.first<<' '<<a.second;
    for(W w:V)std::cout<<' '<<w;
    std::cout<<'\n';
   }
  }
  std::cout<<"center "<<trial++<<' '<<q<<' '<<g<<' '<<P.first<<' '<<P.second<<' '<<E.size()<<' '<<D.r<<' '<<yes<<'\n';
 }
 std::cerr<<"bank used "<<used<<" centers "<<trial<<" candidate checks "<<checks<<" same gauge "<<common<<" rank two "<<rank2<<" edges "<<nEd<<" triples "<<trips<<" stars "<<full<<" rankhist";
 for(W v:rankhist)std::cerr<<' '<<v;std::cerr<<'\n';
}
