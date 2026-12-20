#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<U,16>A{},T{};unsigned r=0;
 bool add(U x,U y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<U,U> get(U x)const{U y=0;for(int z=15;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
using B7=std::array<U,7>;using G7=std::array<W,7>;using Matrix=std::array<U,16>;using Atom=uint32_t;
struct Row{B7 v;G7 m;};
struct Test{unsigned q,g,c;std::vector<unsigned>md;W Z,A3;G7 gate;std::unordered_map<Atom,W> atoms;};
std::array<unsigned,7>A,B;
Matrix embed(const B7 &m){Matrix X{};for(unsigned e=0;e<7;e++)for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)if(m[e]>>(4*i+j)&1)for(unsigned b=0;b<4;b++)if(A[e]>>b&1)X[4*i+b]^=B[e]<<(4*j);return X;}
void toggle(Matrix&X,U a,U b){for(unsigned e=0;e<16;e++)if(a>>e&1)X[e]^=b;}
std::vector<Atom> atoms(const Matrix&M,bool audit){
 Lin K;std::vector<U> U0;std::array<U,16>Cols{};
 for(unsigned j=0;j<16;j++){
  for(unsigned i=0;i<16;i++)if(M[i]>>j&1)Cols[j]|=1<<i;
  if(K.add(Cols[j],1<<K.r))U0.push_back(Cols[j]);
 }
 assert(K.r==3);
 std::array<U,8>C{},R{};std::array<U,3>B0{};
 for(unsigned j=0;j<16;j++){auto [r,v]=K.get(Cols[j]);assert(!r);for(unsigned i=0;i<3;i++)if(v>>i&1)B0[i]|=1<<j;}
 for(unsigned x=0;x<8;x++)for(unsigned i=0;i<3;i++)if(x>>i&1){C[x]^=U0[i];R[x]^=B0[i];}
 std::vector<Atom> D;
 for(unsigned i=1;i<8;i++)for(unsigned j=1;j<8;j++)if(rc3::parity(i&j)){
  if(audit){Matrix R0=M;toggle(R0,C[i],R[j]);Lin B;for(U u:R0)B.add(u);assert(B.r==2);}
  D.push_back((Atom(C[i])<<16)|R[j]);
 }
 assert(D.size()==28);return D;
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
 auto out=[&](Atom t,G7 V){
  B7 P{};
  for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
   auto [r,w]=outer.get(rc3::mat(t>>(16+4*i)&15,t>>(4*j)&15));if(r)return true;
   for(unsigned e=0;e<7;e++)if(w>>e&1)P[e]|=1<<(4*i+j);
  }
  unsigned e=0;while(e<7&&!P[e])++e;assert(e<7);
  for(unsigned x=e+1;x<7;x++)assert(!P[x]);
  V[e]&=~all[P[e]];return V[e]!=0;
 };
 std::vector<Test>T;std::array<std::array<std::vector<unsigned>,64>,317>Target;
 std::ifstream I(argv[1]);unsigned q,g,c,n;assert(I);
 while(I>>q>>g>>c>>n){
  Test X{q,g,c};assert(n==1||n==2);
  X.gate.fill((W(1)<<36)-1);X.gate[0]=W(1)<<((g&63)-1);
  for(unsigned j=0;j<n;j++){
   unsigned m;I>>m;assert(m<3);X.md.push_back(m);
   const unsigned e=rc3::Lines[m][1],f=rc3::Lines[m][2];
   X.gate[e]=W(1)<<((g>>(6*(2*j+1))&63)-1);X.gate[f]=W(1)<<((g>>(6*(2*j+2))&63)-1);
  }
  I>>X.Z>>X.A3;assert(__builtin_popcountll(X.Z)<=2);
  for(W u=X.A3&~X.Z;u;u&=u-1)Target[q][__builtin_ctzll(u)].push_back(T.size());
  T.push_back(std::move(X));
 }
 std::ifstream S(argv[2]);unsigned t,r;Row X;W inputs=0,used=0,checks=0,audits=0,gadds=0;
 while(S>>q>>t>>r){
  for(U&u:X.v)S>>u;for(W &u:X.m)S>>u;
  ++inputs;if(r!=3||Target[q][t].empty())continue;
  std::vector<Atom>AA;
  for(unsigned id:Target[q][t]){
   auto &Y=T[id];G7 G;bool ok=true;++checks;
   for(unsigned e=0;e<7;e++){G[e]=X.m[e]&Y.gate[e];if(!G[e]){ok=false;break;}}
   if(!ok)continue;
   if(AA.empty()){const bool audit=used%997==0;AA=atoms(embed(X.v),audit);++used;audits+=audit;}
   for(Atom a:AA)if(out(a,G)){auto [it,fresh]=Y.atoms.try_emplace(a,0);it->second|=W(1)<<t;gadds+=fresh;}
  }
 }
 assert(inputs==1394820);
 unsigned slot=0;
 for(const auto &[q,g,c,md,Z,A3,ga,At]:T){
  std::cout<<slot<<' '<<q<<' '<<g<<' '<<c<<' '<<md.size();
  for(unsigned m:md)std::cout<<' '<<m;
  std::vector<std::pair<Atom,W>> R;const unsigned need=c==193?4:3;
  for(const auto &[a,u]:At){
   assert((u&A3)==u&&!(u&Z));
   const W V=u|(Z&A3);
   Lin R0;for(W v=V;v;v&=v-1)R0.add(__builtin_ctzll(v));
   if(R0.r>=need)R.emplace_back(a,V);
  }
  std::cout<<' '<<Z<<' '<<A3<<' '<<R.size()<<'\n';
  std::sort(R.begin(),R.end());
  for(const auto &[a,u]:R)std::cout<<(a>>16)<<' '<<(a&65535)<<' '<<u<<'\n';++slot;
 }
 std::cerr<<"bank inputs "<<inputs<<" used "<<used<<" ambient rank-drop audits "<<audits<<" domain slots "<<slot<<" candidate checks "<<checks<<" distinct literal stand-ins "<<gadds<<'\n';
}
