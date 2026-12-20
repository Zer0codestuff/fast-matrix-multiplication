// Code 17 is a four-triangle star. If the exterior center has relaxed label zero,
// the four pair sums of its other endpoints are all rank-two elements of W*.
#include <array>
#include <algorithm>

#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct R{unsigned a,b,c;};
struct Lin{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){x^=A[z];y^=T[z];}return {x,y};}
};
U mat(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
std::array<R,7>F;std::array<std::array<R,7>,36>G;
std::array<std::array<U,65536>,36>res{};
std::array<std::array<unsigned char,65536>,36>word{};
std::array<std::array<std::vector<U>,65536>,36> fibers;
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3)return 1;
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 unsigned n;std::cin>>n;assert(n==36);for(auto &g:G)for(auto &t:g)std::cin>>t.a>>t.b>>t.c;
 for(unsigned g=0;g<36;g++){
  Lin B;for(unsigned j=0;j<7;j++){const auto &t=G[g][j];assert(B.add(mat(t.a,t.b),1<<j));}
  for(unsigned x=0;x<65536;x++){const auto [r,p]=B.get(x);res[g][x]=r;word[g][x]=p;}
  for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++){U x=mat(a,b);fibers[g][res[g][x]].push_back(x);}
 }
 std::array<std::array<unsigned,3>,3> line={{{0,1,5},{0,2,3},{0,4,6}}};
 std::array<std::set<W>,3> A;std::ifstream Src(argv[1]);std::array<U,7>X;W all=0;
 while(Src>>X[0]>>X[1]>>X[2]>>X[3]>>X[4]>>X[5]>>X[6]){
  ++all;for(unsigned z=0;z<3;z++){auto [e,f,g]=line[z];A[z].insert(W(X[e])|(W(X[f])<<16)|(W(X[g])<<32));}
 }
 assert(all==2069925);for(auto &v:A)assert(v.size()==319726);
 std::ifstream I(argv[2]);unsigned id;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,no=0,b0=0,b1=0,b2=0;
 while(I>>id>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  unsigned ns;I>>ns;assert(ns);std::vector<uint32_t> charts(ns);uint32_t universe=0;for(auto &u:charts){I>>u;assert(__builtin_popcount(u)==4);universe|=u;}
  unsigned l=0;while(line[l]!=E){if(++l==3)std::abort();}
  Lin H,Q;std::vector<unsigned> coords;
  for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(mat(F[e].c,__builtin_ctz(p)),1<<H.r);
  assert(H.r==5);
  std::array<std::array<U,128>,3> pack{};
  for(unsigned e=0;e<3;e++){
   unsigned off=coords.size();std::vector<unsigned>P;
   for(unsigned p=foot[E[e]];p;p&=p-1){const auto j=__builtin_ctz(p);auto f=std::find_if(G[g[e]].begin(),G[g[e]].end(),[&](const auto&t){return t.c==j;});assert(f!=G[g[e]].end());P.push_back(f-G[g[e]].begin());coords.push_back(H.get(mat(F[E[e]].c,j)).second);}
   for(unsigned u=0;u<128;u++)for(unsigned j=0;j<P.size();j++)pack[e][u]|=(u>>P[j]&1)<<(off+j);
  }
  std::set<unsigned> valid;std::array<uint32_t,1024> cov{};
  for(unsigned j=0;j<32;j++){unsigned u=0;for(unsigned p=0;p<coords.size();p++)u|=(__builtin_popcount(j&coords[p])&1)<<p;valid.insert(u);Q.add(u);if(universe>>j&1)cov[u]|=uint32_t(1)<<j;}
  assert(Q.r==4||Q.r==5);unsigned need=4-(5-Q.r);
  std::array<std::map<U,uint32_t>,3> C;uint32_t outside=0;
  for(auto z:A[l]){
   std::array<U,3>x{U(z),U(z>>16),U(z>>32)};unsigned count=0,pos=0,raw=0;
   for(unsigned e=0;e<3;e++){
    if(res[g[e]][x[e]]){++count;pos=e;}
    raw|=pack[e][word[g[e]][x[e]]];
   }
   if(!count){++b0;outside|=cov[raw];continue;}
   if(count>1)continue;
   ++b1;
   unsigned e=pos;
   for(U q:fibers[g[e]][res[g[e]][x[e]]]){
    unsigned z=raw^pack[e][word[g[e]][q]];
    if(cov[z]){C[e][q]|=cov[z];++b2;}
   }
  }
  std::vector<uint32_t> poss;for(auto q:charts){
   bool ok=(q&~outside)==0;
   if(!ok)for(unsigned e=0;e<3&&!ok;e++)for(auto [p,M]:C[e])if(!(q&~M)){ok=true;break;}
   if(ok)poss.push_back(q);
  }
  std::cout<<id<<' '<<g[0]<<' '<<g[1]<<' '<<g[2];for(auto q:poss)std::cout<<' '<<q;std::cout<<'\n';
  ++total;no+=poss.empty();
 }
 std::cerr<<"tuple count "<<total<<" excluded "<<no<<" all native projected blocks "<<b0<<" one missing block "<<b1<<" valid literal localized centers "<<b2<<'\n';
}
