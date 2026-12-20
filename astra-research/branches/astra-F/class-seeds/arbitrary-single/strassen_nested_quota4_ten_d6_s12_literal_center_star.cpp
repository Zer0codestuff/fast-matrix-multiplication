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
bool rank2(W V){
 unsigned a=0,b=0,ma=0,mb=0;
 for(;V;V>>=8){
  unsigned v=V&255;
  if(v&ma)v^=a;
  if(v&mb)v^=b;
  if(!v)continue;
  if(b)return false;
  const unsigned p=1u<<(31-__builtin_clz(v));
  if(a){b=v;mb=p;}else{a=v;ma=p;}
 }
 return true;
}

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

 std::array<std::vector<std::pair<unsigned,unsigned>>,128> isolated;
 for(unsigned l=1;l<16;l++)for(unsigned r=1;r<16;r++){
  unsigned k=0;for(unsigned e=0;e<7;e++)k|=(rc3::parity(l&F[e].a)&rc3::parity(r&F[e].b))<<e;
  if(__builtin_popcount(k)<=2)isolated[k].emplace_back(l,r);
 }
 std::array<bool,65536> good4{};
 for(unsigned v=0;v<65536;v++)good4[v]=rc3::rank(v)<=2;
 std::array<std::array<W,65536>,7> marker{};
 W epoch=0,puretests=0,pairtests=0,skip=0;
 std::ifstream I(argv[1]);assert(I);unsigned id,gp,code,nl,nf;L7 f{};W dom=0,comparisons=0,ok=0;unsigned maxrank=0;
 while(I>>id>>gp>>code>>nl){
  assert(nl==1||nl==2);std::vector<unsigned> modes(nl);for(auto &u:modes){I>>u;assert(u<3);}
  for(auto &u:f)I>>u;
  I>>nf;assert(nf);
  std::array<unsigned,7> gauge{};gauge.fill(36);gauge[0]=(gp&63)-1;assert(gauge[0]<36);
  for(unsigned i=0;i<nl;i++){
   const unsigned p=rc3::Lines[modes[i]][1],q=rc3::Lines[modes[i]][2];assert(gauge[p]==36&&gauge[q]==36);
   gauge[p]=(gp>>(6*(2*i+1))&63)-1;gauge[q]=(gp>>(6*(2*i+2))&63)-1;
   assert(gauge[p]<36&&gauge[q]<36);
  }
  Lin C;std::array<std::vector<unsigned>,7>cols;unsigned sz=0;
  for(unsigned e=0;e<7;e++){
   assert((gauge[e]<36)==(f[e]!=0));
   for(unsigned p=f[e];p;p&=p-1){C.add(rc3::mat(F[e].c,__builtin_ctz(p)),1<<C.r);++sz;}
  }
  assert(C.r==6&&sz==12);
  std::array<std::array<std::vector<U>,64>,7>A;
  for(unsigned e=0;e<7;e++)if(f[e]){
   std::vector<unsigned> t;const auto &g=G[gauge[e]];
   for(unsigned p=f[e];p;p&=p-1){
    const unsigned j=__builtin_ctz(p);unsigned k=0;while(k<7&&g[k].c!=j)++k;assert(k<7);t.push_back(k);
    cols[e].push_back(C.get(rc3::mat(F[e].c,j)).second);
   }
   std::array<std::vector<U>,128> block;
   for(unsigned q=0;q<128;q++){
    unsigned p=0;for(unsigned i=0;i<t.size();i++)p|=(q>>t[i]&1)<<i;
    block[p].push_back(M[gauge[e]][q]);
   }
   for(unsigned p=1;p<64;p++){
    unsigned q=0;for(unsigned j=0;j<cols[e].size();j++)q|=(__builtin_popcount(p&cols[e][j])&1)<<j;
    A[e][p]=block[q];
   }
  }
  std::array<W,7> dist{};unsigned alive=0;
  for(unsigned s=0;s<nf;s++){
   unsigned p,t,a,b;const unsigned c=0,d=0;W A4;I>>p>>t>>a>>b>>A4;
   assert(p<64&&t<64&&a&&b&&((p&&t&&p!=t)||(!p&&!t)));
   const unsigned needed=code==187?4:code==194?5:code==193?4:3;
   assert(code==187||code==193||code==194||code==198);
   std::array<std::array<W,6>,3> target{};
   auto proj=[](unsigned a,const std::array<unsigned,2>&L){
    unsigned z=0;for(unsigned u=0;u<2;u++)for(unsigned j=0;j<4;j++)z|=(__builtin_popcount((a>>(4*j)&15)&L[u])&1)<<(4*u+j);return z;
   };
   auto dy8=[](unsigned a,unsigned b){W z=0;for(;a;a&=a-1)z|=W(b)<<(8*__builtin_ctz(a));return z;};
   for(unsigned m:modes)for(unsigned t=0;t<6;t++){
    const auto &[L,R]=Proj[m][t];
    target[m][t]=dy8(proj(a,L),proj(b,R))^dy8(proj(c,L),proj(d,R));
   }
   ++epoch;std::array<std::vector<U>,128> target4;
   auto p4=[](unsigned x,unsigned h){unsigned z=0;for(unsigned i=0;i<4;i++)z|=rc3::parity((x>>(4*i)&15)&h)<<i;return z;};
   for(unsigned u=0;u<128;u++)for(const auto &[l,r]:isolated[u])
    target4[u].push_back(rc3::mat(p4(a,l),p4(b,r))^rc3::mat(p4(c,l),p4(d,r)));
   W viable=A4;
   for(unsigned e=0;e<7;e++)if(f[e]){
    for(U x:M[gauge[e]]){
     bool good=true;
     for(U y:target4[1<<e]){++puretests;if(!good4[x^y]){good=false;break;}}
     if(good)marker[e][x]=epoch;
    }
    for(W P=viable;P;P&=P-1){
     const unsigned v=__builtin_ctzll(P);
     if(std::none_of(A[e][v].begin(),A[e][v].end(),[&](U x){return marker[e][x]==epoch;}))viable&=~(W(1)<<v);
    }
   }
   auto pair_ok=[&](unsigned e,unsigned f,U x,U y){
    const U z=x^y;for(U t:target4[(1<<e)|(1<<f)]){++pairtests;if(!good4[z^t])return false;}return true;
   };
   ++dom;Lin H;if(p){assert(H.add(p)&&H.add(t));}W span=0;
   for(W V=viable&~(W(1)|(W(1)<<p));V;V&=V-1){
    const unsigned v=__builtin_ctzll(V);if(!H.get(v).first)continue;
    bool yes=false;
    for(U A0:A[0][v]){
     if(marker[0][A0]!=epoch)continue;
     bool all=true;
     for(unsigned m:modes){
      const unsigned e=rc3::Lines[m][1],f=rc3::Lines[m][2];bool found=false;
      for(U B:A[e][v]){
      if(marker[e][B]!=epoch||!pair_ok(0,e,A0,B))continue;
      for(U C:A[f][v]){
       if(marker[f][C]!=epoch||!pair_ok(0,f,A0,C)||!pair_ok(e,f,B,C))continue;
       ++comparisons;bool fit=true;
       for(unsigned k=0;k<6&&fit;k++){const auto &P=PS[m][k];fit=rank2(P[0][A0]^P[1][B]^P[2][C]^target[m][k]);}
       if(fit){found=true;break;}
      }
      if(found)break;
     }
      if(!found){all=false;break;}
     }
     if(all){yes=true;break;}
    }
    if(yes){assert(H.add(v));span|=W(1)<<v;}
    if(H.r>=needed)break;
   }
   ++dist[H.r];maxrank=std::max(maxrank,H.r);
   if(H.r>=needed){++ok;++alive;std::cout<<"match "<<id<<' '<<gp<<' '<<code<<' '<<p<<' '<<t<<' '<<a<<' '<<b<<' '<<A4<<' '<<H.r<<' '<<span<<'\n';}

  }
  std::cout<<"profile "<<id<<' '<<gp<<' '<<code<<' '<<nf<<" survivors "<<alive<<" rankhist";for(auto h:dist)std::cout<<' '<<h;std::cout<<'\n';std::cout.flush();
 }
 assert(I.eof());std::cerr<<"gauge/anchor rows "<<dom<<" simultaneous tile comparisons "<<comparisons<<" maxrank "<<maxrank<<" above4 "<<ok<<'\n';std::cerr<<"pure 4x4 tests "<<puretests<<" pair 4x4 tests "<<pairtests<<'\n';
}
