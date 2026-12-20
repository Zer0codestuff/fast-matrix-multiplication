#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <cstdint>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<U,16>A{},T{};unsigned r=0;
 bool add(U x,U y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<U,U> get(U x)const{U y=0;for(int z=15;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
unsigned rank8(W V,unsigned cutoff){Lin A;for(unsigned i=0;i<8;i++){A.add(V>>(8*i)&255);if(A.r>cutoff)return A.r;}return A.r;}
struct R{unsigned a,b,c;};
using L7=std::array<U,7>;
using T3=std::array<U,3>;
using B64=std::array<std::array<std::vector<W>,3>,6>;
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=2)return 1;

 std::array<R,7>F;for(auto &u:F)std::cin>>u.a>>u.b>>u.c;
 unsigned n;std::cin>>n;assert(n==36);std::array<std::array<R,7>,36>G;std::array<std::array<U,128>,36>M;
 for(unsigned g=0;g<36;g++){
  for(auto &u:G[g])std::cin>>u.a>>u.b>>u.c;
  M[g][0]=0;
  for(unsigned s=1;s<128;s++){auto t=G[g][__builtin_ctz(s)];M[g][s]=M[g][s&(s-1)]^rc3::mat(t.a,t.b);}
 }
 std::array<B64,3> PS;
 std::array<std::array<std::array<std::array<unsigned,2>,2>,6>,3> Proj{};
 for(unsigned mode=0;mode<3;mode++){
  const auto E=rc3::Lines[mode];unsigned O=127;
  for(unsigned e:E)O^=1u<<e;
  unsigned np=0;
  for(unsigned l=O;l;l=(l-1)&O)if(__builtin_popcount(l)==2){
   const unsigned r=O^l;
   auto vec=[&](unsigned W0,bool right){
    std::vector<unsigned> X;Lin A;
    for(unsigned u=1;u<16;u++){
     bool ok=true;for(unsigned w=W0;w;w&=w-1){const auto &t=F[__builtin_ctz(w)];if(__builtin_popcount(u&(right?t.b:t.a))&1)ok=false;}
     if(ok&&A.add(u))X.push_back(u);
    }
    assert(X.size()==2);return X;
   };
   const auto L=vec(l,false),R=vec(r,true);
   Proj[mode][np]={std::array<unsigned,2>{L[0],L[1]},std::array<unsigned,2>{R[0],R[1]}};
   for(unsigned e=0;e<3;e++){
    auto &Z=PS[mode][np][e];Z.assign(65536,0);
    std::array<W,16>C{};
    for(unsigned u=0;u<2;u++)for(unsigned v=0;v<2;v++)if((__builtin_popcount(L[u]&F[E[e]].a)&1)&&(__builtin_popcount(R[v]&F[E[e]].b)&1)){
     for(unsigned j=0;j<16;j++)C[j]^=W(1)<<(8*(4*u+j/4)+4*v+j%4);
    }
    for(unsigned s=1;s<65536;s++)Z[s]=Z[s&(s-1)]^C[__builtin_ctz(s)];
   }
   ++np;
  }
  assert(np==6);
 }
 std::ifstream I(argv[1]);unsigned id,w,nf,p0,p1;L7 f{};
 for(unsigned mode=0;mode<3;mode++)for(unsigned np=0;np<6;np++){
  const auto &[L,R]=Proj[mode][np];
  std::cout<<"basis "<<mode<<' '<<np<<' '<<L[0]<<' '<<L[1]<<' '<<R[0]<<' '<<R[1];
  for(unsigned e=0;e<3;e++)for(unsigned j=0;j<16;j++)std::cout<<' '<<PS[mode][np][e][1u<<j];
  std::cout<<'\n';
 }
 auto proj=[](unsigned a,const std::array<unsigned,2>&L){
  unsigned z=0;for(unsigned u=0;u<2;u++)for(unsigned j=0;j<4;j++)z|=(__builtin_popcount((a>>(4*j)&15)&L[u])&1)<<(4*u+j);return z;
 };
 auto dy8=[](unsigned a,unsigned b){W z=0;for(;a;a&=a-1)z|=W(b)<<(8*__builtin_ctz(a));return z;};
 while(I>>id>>w>>f[0]>>f[1]>>f[2]>>f[3]>>f[4]>>f[5]>>f[6]>>p0>>p1>>nf){
  std::array<unsigned,3>E;for(unsigned i=0,j=0;i<7;i++)if(f[i])E[j++]=i;
  unsigned mode=0;while(mode<3&&rc3::Lines[mode]!=E)++mode;assert(mode<3);
  for(unsigned j=0;j<nf;j++){
   unsigned a,b,c,d;std::array<W,7>G0;I>>a>>b>>c>>d;for(W &u:G0)I>>u;
   std::cout<<"target "<<id<<' '<<j<<' '<<mode<<' '<<a<<' '<<b<<' '<<c<<' '<<d;
   for(unsigned t=0;t<6;t++){const auto &[L,R]=Proj[mode][t];std::cout<<' '<<(dy8(proj(a,L),proj(b,R))^dy8(proj(c,L),proj(d,R)));}
   std::cout<<'\n';
  }
 }
}
