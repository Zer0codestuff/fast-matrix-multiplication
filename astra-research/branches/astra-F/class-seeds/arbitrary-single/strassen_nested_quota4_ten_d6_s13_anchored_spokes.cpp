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
 std::ifstream I(argv[1]);unsigned id,w,nf,p0,p1;L7 f{};W dom=0,comparisons=0,positions=0,ok=0;unsigned maxrank=0;
 while(I>>id>>w>>f[0]>>f[1]>>f[2]>>f[3]>>f[4]>>f[5]>>f[6]>>p0>>p1>>nf){
  std::array<unsigned,3>E;for(unsigned i=0,j=0;i<7;i++)if(f[i]){assert(j<3);E[j++]=i;}
  unsigned mode=0;while(mode<3&&rc3::Lines[mode]!=E)++mode;assert(mode<3);
  Lin H;std::array<std::vector<unsigned>,3>cols;
  for(unsigned e=0;e<3;e++)for(unsigned p=f[E[e]];p;p&=p-1)H.add(rc3::mat(F[E[e]].c,__builtin_ctz(p)),1u<<H.r);
  assert(H.r==6);
  std::array<std::array<std::array<std::vector<U>,128>,36>,3>A;
  for(unsigned e=0;e<3;e++){
   std::vector<unsigned> Q;for(unsigned m=f[E[e]];m;m&=m-1){const unsigned j=__builtin_ctz(m);cols[e].push_back(H.get(rc3::mat(F[E[e]].c,j)).second);Q.push_back(j);}
   for(unsigned g=0;g<36;g++){
    std::vector<unsigned>I;for(unsigned q:Q){unsigned j=0;while(j<7&&G[g][j].c!=q)++j;if(j<7)I.push_back(j);}
    if(I.size()!=Q.size())continue;
    for(unsigned b=0;b<128;b++){unsigned r=0;for(unsigned j=0;j<I.size();j++)r|=(b>>I[j]&1)<<j;A[e][g][r].push_back(M[g][b]);}
   }
  }
  std::array<std::array<unsigned,64>,3>S{};
  std::array<unsigned,4096*2> enc{};
  for(unsigned p=1;p<64;p++){
   unsigned raw=0,off=0;
   for(unsigned e=0;e<3;e++){
    for(unsigned j=0;j<cols[e].size();j++)S[e][p]|=(__builtin_popcount(p&cols[e][j])&1)<<j;
    raw|=S[e][p]<<off;off+=cols[e].size();
   }
   assert(raw&&raw<8192&&!enc[raw]);enc[raw]=p;
  }
  const unsigned p=enc[p0],q=enc[p1];assert(p&&q&&p!=q);
  unsigned alive=0;std::array<W,7>dist{};
  for(unsigned s=0;s<nf;s++){
   unsigned a,b,c,d;std::array<W,7>G0;I>>a>>b>>c>>d;for(W &u:G0)I>>u;
   std::array<W,6> target{};
   auto proj=[](unsigned a,const std::array<unsigned,2>&L){
    unsigned z=0;for(unsigned u=0;u<2;u++)for(unsigned j=0;j<4;j++)z|=(__builtin_popcount((a>>(4*j)&15)&L[u])&1)<<(4*u+j);return z;
   };
   auto dy8=[](unsigned a,unsigned b){W z=0;for(;a;a&=a-1)z|=W(b)<<(8*__builtin_ctz(a));return z;};
   for(unsigned t=0;t<6;t++){const auto &[L,R]=Proj[mode][t];target[t]=dy8(proj(a,L),proj(b,R))^dy8(proj(c,L),proj(d,R));}
   W allowed[3]={G0[E[0]],G0[E[1]],G0[E[2]]};
   for(W gg=allowed[0];gg;gg&=gg-1)for(W hh=allowed[1];hh;hh&=hh-1)for(W kk=allowed[2];kk;kk&=kk-1){
    const unsigned g=__builtin_ctzll(gg),h=__builtin_ctzll(hh),k=__builtin_ctzll(kk);
    ++dom;Lin H;H.add(p);H.add(q);
    W mask=0;
    for(unsigned v=1;v<64;v++)if(v!=p&&v!=q&&v!=(p^q)){
     bool yes=false;
     for(U a:A[0][g][S[0][v]])for(U b:A[1][h][S[1][v]])for(U c:A[2][k][S[2][v]])if(!yes){
      ++comparisons;bool fit=true;
      for(unsigned j=0;j<6&&fit;j++){
       const auto &P=PS[mode][j];fit=rank8(P[0][a]^P[1][b]^P[2][c]^target[j],2)<=2;
      }
      if(fit)yes=true;
     }
     if(yes){mask|=W(1)<<v;H.add(v);}
    }
    ++dist[H.r];maxrank=std::max(maxrank,H.r);
    if(H.r>=5){++ok;++alive;std::cout<<"match "<<id<<' '<<s<<' '<<g<<' '<<h<<' '<<k<<' '<<mask<<' '<<H.r<<'\n';}
    ++positions;
   }
  }
  std::cout<<"profile "<<id<<' '<<nf<<" survivors "<<alive<<" rankhist";for(auto h:dist)std::cout<<' '<<h;std::cout<<'\n';
 }
 std::cerr<<"gauge pairs "<<dom<<" comparisons "<<comparisons<<" maxrank "<<maxrank<<" above4 "<<ok<<" positions "<<positions<<'\n';
}
