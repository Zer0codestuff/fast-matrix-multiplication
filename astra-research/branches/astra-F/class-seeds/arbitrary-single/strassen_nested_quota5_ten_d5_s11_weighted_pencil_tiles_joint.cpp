#include "strassen_nested_rank3_triplet_atlas.hpp"
#include "strassen_nested_quota5_rank_pencil_weighted.hpp"
#include "strassen_nested_quota5_ten_d5_s11_weighted_pencil_types.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <set>
#include <map>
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
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=8)return 1;
 std::ifstream Load(argv[6]),Load1(argv[7]);
 std::map<std::array<unsigned,4>,std::vector<W>> previous;
 std::map<std::array<unsigned,4>,std::array<W,3>> previous1;

 std::vector<std::pair<std::array<unsigned,3>,std::array<unsigned,3>>> Q;
 for(unsigned u=1;u<32;u++)for(unsigned v=u+1;v<32;v++)if((u^v)>v)for(auto T:WT){
  do {Q.push_back({{u,v,u^v},T});}while(std::next_permutation(T.begin(),T.end()));
 }
 assert(Q.size()==155*28);
 const unsigned nbits=(Q.size()+63)/64;uint64_t tests=0,testedplanes=0,cut=0;
 {unsigned q,w,m,a,b,c;
  while(Load>>q>>w>>m>>a>>b>>c){auto &V=previous[{q,a,b,c}];V.resize(nbits);for(auto &u:V)Load>>u;}
  while(Load1>>q>>w>>m>>a>>b>>c){auto &V=previous1[{q,a,b,c}];for(auto &u:V)Load1>>u;}}
 assert(previous.size()==1296&&previous1.size()==1296);

 const std::array<unsigned,3> E{unsigned(std::stoul(argv[3])),unsigned(std::stoul(argv[4])),unsigned(std::stoul(argv[5]))};
 assert(E[0]<E[1]&&E[1]<E[2]&&E[2]<7);
 unsigned realMode=0;while(realMode<3&&rc3::Lines[realMode]!=E)++realMode;
 rc3::load({"strassen_nested_quota3_rank3_outer_profile_wide_r1.txt","strassen_nested_quota3_rank3_outer_profile_wide_r2.txt","strassen_nested_quota3_rank3_outer_profile_wide_r3.txt"});
 std::array<R,7>F;for(auto &u:F)std::cin>>u.a>>u.b>>u.c;
 unsigned n;std::cin>>n;assert(n==36);std::array<std::array<R,7>,36>G;std::array<std::array<U,128>,36>M;
 for(unsigned g=0;g<36;g++){
  for(auto &u:G[g])std::cin>>u.a>>u.b>>u.c;
  M[g][0]=0;
  for(unsigned s=1;s<128;s++){auto t=G[g][__builtin_ctz(s)];M[g][s]=M[g][s&(s-1)]^rc3::mat(t.a,t.b);}
 }
 std::ifstream K(argv[2]);unsigned ng;K>>ng;assert(ng==6);
 std::array<std::array<unsigned,36>,6>perm;
 for(auto &P:perm){
  std::vector<unsigned>A(4),B(4);for(auto &u:A)K>>u;for(auto &u:B)K>>u;
  std::array<bool,36>used{};
  for(unsigned i=0;i<36;i++){
   unsigned j=0;
   for(;j<36;j++){
    unsigned n=0;
    for(const auto &[a,b,c]:G[i]){
     const unsigned x=rc3::linear(A,a),y=rc3::linear(B,b);
     for(const auto &[u,v,w]:G[j])if(u==x&&v==y&&w==c)++n;
    }
    if(n==7)break;
   }
   assert(j<36&&!used[j]);used[j]=true;P[i]=j;
  }
 }
 std::array<std::unordered_map<W,unsigned char>,3> quick;uint64_t cachehit=0;
 std::array<B64,3> PS;
 for(unsigned mode=0;mode<1;mode++){unsigned O=127;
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
 std::ifstream I(argv[1]);unsigned id,w,mode;L7 f{};W dom=0,comparisons=0,tests3=0;
 while(I>>id>>w>>mode>>f[0]>>f[1]>>f[2]>>f[3]>>f[4]>>f[5]>>f[6]){
  assert(mode==0);
  for(unsigned e:E)assert(f[e]);
  Lin H;std::array<std::vector<unsigned>,3>cols,opt;
  for(unsigned e=0;e<7;e++)for(unsigned p=f[e];p;p&=p-1)H.add(rc3::mat(F[e].c,__builtin_ctz(p)),1u<<H.r);
  assert(H.r==5);
  std::array<std::array<std::array<std::vector<U>,128>,36>,3>A;
  for(unsigned e=0;e<3;e++){
   std::vector<unsigned> Q;for(unsigned m=f[E[e]];m;m&=m-1){const unsigned j=__builtin_ctz(m);cols[e].push_back(H.get(rc3::mat(F[E[e]].c,j)).second);Q.push_back(j);}
   for(unsigned g=0;g<36;g++){
    std::vector<unsigned>I;for(unsigned q:Q){unsigned j=0;while(j<7&&G[g][j].c!=q)++j;if(j<7)I.push_back(j);}
    if(I.size()!=Q.size())continue;opt[e].push_back(g);
    for(unsigned b=0;b<128;b++){unsigned r=0;for(unsigned j=0;j<I.size();j++)r|=(b>>I[j]&1)<<j;A[e][g][r].push_back(M[g][b]);}
   }
  }
  std::array<std::array<unsigned,64>,3>S{};
  for(unsigned p=1;p<32;p++)for(unsigned e=0;e<3;e++)for(unsigned j=0;j<cols[e].size();j++)S[e][p]|=(__builtin_popcount(p&cols[e][j])&1)<<j;
  for(unsigned g:opt[0])for(unsigned h:opt[1])for(unsigned k:opt[2]){
   const std::array<unsigned,3> current{g,h,k};std::set<std::array<unsigned,3>> G0;
   for(const auto &P:perm)G0.insert({P[g],P[h],P[k]});
   if(current!=*G0.begin())continue;
   dom+=G0.size();
   std::vector<W> R=previous.at({id,g,h,k});
   const auto &R1=previous1.at({id,g,h,k});
   for(unsigned p=0;p<155;p++)if(R1[p>>6]>>(p&63)&1){const auto j=28*p;R[j>>6]|=W(1)<<(j&63);}
   struct V6 {std::array<W,6>a;unsigned r;};
   std::array<std::vector<V6>,32>Z;
   for(unsigned p=1;p<32;p++){
    auto &L=Z[p];
    for(U a:A[0][g][S[0][p]])for(U b:A[1][h][S[1][p]])for(U c:A[2][k][S[2][p]]){
     std::array<W,6> x{};unsigned r=0;
     for(unsigned j=0;j<6&&r<=6;j++){
      const auto &P=PS[mode][j];x[j]=P[0][a]^P[1][b]^P[2][c];
      r=std::max(r,rank8(x[j],6));
     }
     if(r<=6)L.push_back({x,r});
    }
    std::sort(L.begin(),L.end(),[](const auto&a,const auto&b){return std::pair{a.r,a.a}<std::pair{b.r,b.a};});
    L.erase(std::unique(L.begin(),L.end(),[](const auto&a,const auto&b){return a.a==b.a;}),L.end());
   }
   for(unsigned i=0;i<Q.size();i++)if(i%28&&!(R[i>>6]>>(i&63)&1)){
    ++testedplanes;const auto [p,w]=Q[i];
    std::array<unsigned,3> A0{0,1,2},N0{};
    for(unsigned j=0;j<3;j++)N0[j]=std::lower_bound(Z[p[j]].begin(),Z[p[j]].end(),w[j]+1,[](const V6&t,unsigned y){return t.r<y;})-Z[p[j]].begin();
    std::sort(A0.begin(),A0.end(),[&](unsigned a,unsigned b){return N0[a]<N0[b];});
    const unsigned j=A0[0],k=A0[1],l=A0[2];
    bool good=false;
    for(unsigned u=0;u<N0[j];u++){
     const auto &a=Z[p[j]][u].a;
     for(unsigned v=0;v<N0[k];v++){
      const auto &b=Z[p[k]][v].a;
      ++tests;bool ok=true;
      for(unsigned j=0;j<6;j++)if(rank8(a[j]^b[j],w[l])>w[l]){ok=false;break;}
      if(ok)for(unsigned t=0;t<6;t++)if(!pw::possible(p4::T(a[t]),p4::T(b[t]),w[j],w[k],w[l])){ok=false;break;}
      if(ok){good=true;break;}
     }
     if(good)break;
    }
    if(!good){R[i>>6]|=W(1)<<(i&63);++cut;}
   }
   for(const auto &[a,b,c]:G0){
    std::cout<<id<<' '<<w<<' '<<mode<<' '<<a<<' '<<b<<' '<<c;
    for(W r:R)std::cout<<' '<<r;std::cout<<'\n';
   }
  }
  if(rc3::memo.size()>2000000)rc3::memo.clear();
 if(quick[mode].size()>2500000)quick[mode].clear();
 }
 std::cerr<<"gauge tuples "<<dom<<" simultaneous six-tile comparisons "<<comparisons<<" exact rank-three projection tests "<<tests3<<" cache hits "<<cachehit<<" pencil candidate pairs "<<tests<<" plane tests "<<testedplanes<<" rejected orbit planes "<<cut<<'\n';
}
