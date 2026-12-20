#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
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


 struct Case {unsigned trial,q,g;Atom P;std::array<unsigned,3>t;std::array<Atom,6>A;G7 m;};
 std::vector<Case>T;
 std::vector<Row> bank;std::vector<unsigned> covars;
 std::ifstream I(argv[1]);assert(I);std::string line,tag;
 std::map<unsigned,G7> heavy;
 std::map<std::tuple<unsigned,Atom,Atom>,bool> fetch;
 while(std::getline(I,line)){
  std::istringstream V(line);V>>tag;if(tag!="match")continue;
  Case U;V>>U.trial>>U.q>>U.g>>U.P.first>>U.P.second>>U.t[0]>>U.t[1]>>U.t[2];
  for(auto &a:U.A)V>>a.first>>a.second;
  for(W &u:U.m)V>>u;
  assert(U.q==253&&U.P.first&&U.P.second);
  T.push_back(U);
  if(!heavy.count(U.g)){G7 G;G.fill((W(1)<<36)-1);G[0]=W(1)<<((U.g&63)-1);G[4]=W(1)<<((U.g>>6&63)-1);G[6]=W(1)<<((U.g>>12&63)-1);heavy[U.g]=G;}
  for(unsigned i=0;i<6;i++)for(unsigned j=i+1;j<6;j++)if(i/2!=j/2)fetch[{U.g,std::min(U.A[i],U.A[j]),std::max(U.A[i],U.A[j])}]=true;
 }
 assert(T.size()==8064&&fetch.size()==21248&&heavy.size()==36);
 std::ifstream S(argv[2]);unsigned q,t,r;Row X;W inputs=0;
 while(S>>q>>t>>r){
  for(U&u:X.v)S>>u;for(W &u:X.m)S>>u;
  ++inputs;if(q==253){bank.push_back(X);covars.push_back(t);}
 }
 assert(inputs==1394820&&!bank.empty());
 std::vector<Matrix> matrices;for(auto &R:bank)matrices.push_back(embed(R.v));
 std::map<unsigned,std::vector<unsigned>> eligible;
 for(auto &[g,G]:heavy){
  auto &V=eligible[g];
  for(unsigned i=0;i<bank.size();i++){
   const auto &Q=bank[i].m;bool ok=true;
   for(unsigned e=0;e<7;e++)if(!(Q[e]&G[e])){ok=false;break;}
   if(ok)V.push_back(i);
  }
 }
 struct Completion {Atom a;unsigned t;G7 m;auto operator<=>(const Completion&)const=default;};
 std::map<std::tuple<unsigned,Atom,Atom>,std::vector<Completion>> K;
 W tries=0,ones=0,usable=0;
 for(const auto &[F,value]:fetch){
  const auto &[g,a,b]=F;
  Matrix base{};toggle(base,a);toggle(base,b);
  std::set<Completion> C;
  for(unsigned j:eligible[g]){
   const auto &N=matrices[j];U v=0,w=0;bool ok=true;++tries;
   for(unsigned i=0;i<16;i++){
    const U z=N[i]^base[i];if(!z)continue;
    if(v&&v!=z){ok=false;break;}
    v=z;w|=1u<<i;
   }
   if(!ok||!v)continue;++ones;
   Atom P{w,v};if(P==a||P==b||P.first==a.first||P.first==b.first||P.second==a.second||P.second==b.second)continue;
   G7 V;for(unsigned e=0;e<7;e++)V[e]=bank[j].m[e]&heavy[g][e];
   if(!out(P,V))continue;
   C.insert({P,covars[j],V});
  }
  usable+=C.size();K[F]={C.begin(),C.end()};
 }
 auto find=[&](unsigned g,Atom a,Atom b)->const std::vector<Completion>& {
  return K.at({g,std::min(a,b),std::max(a,b)});
 };
 auto common=[&](G7 a,G7 b)->G7{for(unsigned e=0;e<7;e++)a[e]&=b[e];return a;};
 auto nz=[](const G7&M){return std::all_of(M.begin(),M.end(),[](W w){return w;});};
 struct Corner {Atom a;unsigned p;G7 m;auto operator<=>(const Corner&)const=default;};
 std::array<W,4> levels{};W opt=0,tabs=0,full=0;
 for(unsigned i=0;i<T.size();i++){
  const auto &[trial,q,g,P,t,A,M]=T[i];
  std::array<std::array<std::vector<Corner>,2>,3> Bs;
  constexpr std::array<std::pair<unsigned,unsigned>,3> pairs{{{0,1},{0,2},{1,2}}};
  unsigned none=0;
  for(unsigned m=0;m<3;m++){
   const auto [e,f]=pairs[m];
   for(unsigned v=0;v<2;v++){
    std::set<Corner> W0;
    for(const auto &a:find(g,A[2*e],A[2*f+v]))for(const auto &b:find(g,A[2*e+1],A[2*f+(v^1)])){
     if(a.a!=b.a||(a.t^b.t)!=(t[e]^t[f]))continue;
     if(a.a==P||std::find(A.begin(),A.end(),a.a)!=A.end())continue;
     const G7 V=common(common(a.m,b.m),M);
     if(!nz(V))continue;
     W0.insert({a.a,a.t,V});
    }
    Bs[m][v]={W0.begin(),W0.end()};opt+=W0.size();
   }
   none+=Bs[m][0].empty()&&Bs[m][1].empty();
  }
  ++levels[none];
  if(none)continue;
  for(unsigned a=0;a<2;a++)for(unsigned b=0;b<2;b++){
   const unsigned c=a^b^1;
   for(const auto &x:Bs[0][a])for(const auto &y:Bs[1][b])for(const auto &z:Bs[2][c]){
    ++tabs;
    if(x.a==y.a||x.a==z.a||y.a==z.a)continue;
    Lin R;for(unsigned v:t)R.add(v);R.add(x.p);R.add(y.p);R.add(z.p);if(R.r!=6)continue;
    const G7 V=common(common(x.m,y.m),z.m);if(!nz(V))continue;
    ++full;std::cout<<"match "<<i<<' '<<trial<<' '<<q<<' '<<g<<' '<<P.first<<' '<<P.second;
    for(auto X:{x,y,z})std::cout<<' '<<X.a.first<<' '<<X.a.second<<' '<<X.p;
    for(W u:V)std::cout<<' '<<u;std::cout<<'\n';
   }
  }
  std::cout<<"star "<<i<<' '<<trial<<' '<<q<<' '<<g<<' '<<none<<'\n';
 }
 std::cerr<<"unique queried pairs "<<fetch.size()<<" candidate matrices "<<tries<<" rank-one completions "<<ones<<" usable options "<<usable<<" stars "<<T.size()<<" corner options "<<opt<<" full joins attempted "<<tabs<<" survivors "<<full<<" missing corners hist";
 for(W v:levels)std::cerr<<' '<<v;std::cerr<<'\n';
}
