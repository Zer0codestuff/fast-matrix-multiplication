// Necessary affine-rank and duplicate-incidence check for cap-only q4,k9.
// Input: outer factors+ordered 36 inner gauges from the same triple header as F98;
// argv[1]: complete rank-two W* atlas, argv[2]: geometry and possible gauges.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using U=uint16_t;using W=uint64_t;using Mask=uint32_t;
struct Lin{std::array<unsigned,16>P{},C{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;C[t]=y;++r;return true;}x^=P[t];y^=C[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){x^=P[z];y^=C[z];}return {x,y};}
};
unsigned mat(unsigned a,unsigned b){unsigned x=0;for(unsigned i=0;i<4;i++)if(a>>i&1)x|=b<<(4*i);return x;}
std::array<std::array<U,65536>,36> res{};
std::array<std::array<uint8_t,65536>,36> word{};
std::array<std::array<unsigned,7>,36> out;
struct Orient{std::array<unsigned,3>I;std::unordered_set<W>D;};
struct Table{
 static constexpr unsigned L=1<<20;
 std::vector<W> keys=std::vector<W>(L);
 std::vector<Mask> sets=std::vector<Mask>(L);
 std::vector<unsigned> used;
 Table(){used.reserve(330000);}
 static unsigned hash(W x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return (x^(x>>31))&(L-1);}
 void add(W k,unsigned v){unsigned t=hash(k);while(sets[t]&&keys[t]!=k)t=(t+1)&(L-1);if(!sets[t]){keys[t]=k;used.push_back(t);}sets[t]|=Mask(1)<<v;}
 void clear(){for(auto t:used)sets[t]=0;used.clear();}
};
#include "strassen_nested_quota4_nine_cap_fiber_refine_impl.h"
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=5&&argc!=6)return 1;
 std::array<unsigned,7>C;
 for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;C[i]=c;OA[i]=a;OB[i]=b;}
 unsigned n;std::cin>>n;assert(n==36);
 Lin OS;for(unsigned e=0;e<7;e++)assert(OS.add(mat(OA[e],OB[e]),1<<e));
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  unsigned i=0;auto [r,v]=OS.get(mat(a,b));
  for(unsigned j=0;j<16;j++)if(!OS.P[j])Miss[a][b]|=(r>>j&1)<<i++;
 }
 for(unsigned g=0;g<n;g++){
  Lin S;
  for(unsigned j=0;j<7;j++){unsigned a,b,c;std::cin>>a>>b>>c;out[g][j]=c;assert(S.add(mat(a,b),1<<j));}
  for(unsigned x=0;x<65536;x++){const auto [r,v]=S.get(x);res[g][x]=r;word[g][x]=v;if(!r)gm[x]|=W(1)<<g;}
 }
 std::vector<Orient> Lines;
 for(unsigned i=0;i<7;i++)for(unsigned j=i+1;j<7;j++)for(unsigned k=j+1;k<7;k++)if((C[i]^C[j]^C[k])==0)Lines.push_back({{i,j,k},{}});
 assert(Lines.size()==3);
 std::ifstream A(argv[1]);std::array<U,7>X;W all=0;std::vector<Leaf> atlas;atlas.reserve(2070000);
 while(A>>X[0]>>X[1]>>X[2]>>X[3]>>X[4]>>X[5]>>X[6]){
  ++all;atlas.push_back(X);
  for(auto &L:Lines){auto [a,b,c]=L.I;const W z=W(X[a])|(W(X[b])<<16)|(W(X[c])<<32);L.D.insert(z);}
 }
 assert(all==2069925);
 std::cerr<<"rank2 W* atlas "<<all<<"; line projections";for(auto &L:Lines)std::cerr<<' '<<L.D.size();std::cerr<<'\n';
 Table B;
 const W BUDGET=std::stoull(argv[4]);
 std::ofstream dump;if(argc==6)dump.open(argv[5]);
 std::set<std::array<unsigned,4>> include;
 {std::ifstream S(argv[3]); unsigned a,w,l,g,h,j,m,k,r,p,z,t;W x;while(S>>a>>w>>l>>g>>h>>j>>m>>k>>r>>p>>z>>x>>t)if(k)include.insert({a,g,h,j});}
 
 std::ifstream I(argv[2]);unsigned id,weight,ell;std::array<unsigned,3>E,G;std::array<unsigned,7>F;W cases=0,passed=0;
 while(I>>id>>weight>>E[0]>>E[1]>>E[2]>>F[0]>>F[1]>>F[2]>>F[3]>>F[4]>>F[5]>>F[6]>>ell>>G[0]>>G[1]>>G[2]){
  if(!include.count({id,G[0],G[1],G[2]}))continue;
  ++cases;assert(0<ell&&ell<32);
  Lin H,Eval;
  std::vector<unsigned> allpos;
  for(unsigned e=0;e<7;e++)for(unsigned u=F[e];u;u&=u-1){const auto v=mat(C[e],__builtin_ctz(u));H.add(v,1<<H.r);allpos.push_back(v);}
  assert(H.r==5&&allpos.size()==10);
  for(unsigned j=0;j<5;j++){
   unsigned col=0;
   for(unsigned p=0;p<10;p++){const auto [z,x]=H.get(allpos[p]);assert(!z);col|=((x>>j)&1)<<p;}
   assert(Eval.add(col,1<<j));
  }
  std::array<W,1024> enc;std::array<U,1024> dec;
  for(unsigned x=0;x<1024;x++){const auto [r,c]=Eval.get(x);enc[x]=(W(r)<<48)|(W(c)<<58);dec[x]=r?1024:c;}
  auto it=std::find_if(Lines.begin(),Lines.end(),[&](const auto&L){return L.I==E;});
  assert(it!=Lines.end());
  std::array<std::array<U,128>,3> pack;
  unsigned off=0;
  for(unsigned e=0;e<3;e++){
   assert(G[e]<36&&F[E[e]]);
   std::vector<unsigned> idx;
   for(unsigned u=F[E[e]];u;u&=u-1){const auto z=__builtin_ctz(u);const auto it=std::find(out[G[e]].begin(),out[G[e]].end(),z);assert(it!=out[G[e]].end());idx.push_back(it-out[G[e]].begin());}
   for(unsigned v=0;v<128;v++){unsigned x=0;for(unsigned p=0;p<idx.size();p++)x|=((v>>idx[p])&1)<<(off+p);pack[e][v]=x;}
   off+=idx.size();
  }
  assert(off==10);B.clear();
  auto label=[&](U a,U b,U c){
   W R=W(res[G[0]][a])|(W(res[G[1]][b])<<16)|(W(res[G[2]][c])<<32);
   unsigned v=pack[0][word[G[0]][a]]|pack[1][word[G[1]][b]]|pack[2][word[G[2]][c]];
   return R|enc[v];
  };
  const W KeyMask=(W(1)<<58)-1;
  for(auto z:it->D){const auto q=label(U(z),U(z>>16),U(z>>32));B.add(q&KeyMask,q>>58);}
  unsigned mx=0,hard=0,reachable=0,pairs=0;std::map<W,std::vector<Full>> hardb;
  for(unsigned t:B.used){
   const Mask M=B.sets[t];const unsigned size=__builtin_popcount(M);
   if(size<2)continue;
   const auto x=__builtin_ctz(M);bool ok=false;
   for(Mask s=M;s;s&=s-1)if(M>>(ell^__builtin_ctz(s))&1){ok=true;break;}
   if(!ok)continue;
   ++pairs;
   unsigned rank=0;
   std::array<unsigned,5>P{};
   for(Mask s=M&(M-1);s;s&=s-1){unsigned v=x^__builtin_ctz(s);while(v){unsigned n=31-__builtin_clz(v);if(!P[n]){P[n]=v;++rank;break;}v^=P[n];}}
   reachable=std::max(reachable,size);mx=std::max(mx,rank);
   if(rank>=4){++hard;hardb[B.keys[t]];}
  }
  assert(hard);
  for(const auto &A:atlas){
   auto q=label(A[E[0]],A[E[1]],A[E[2]]);
   auto b=hardb.find(q&KeyMask);
   if(b!=hardb.end())b->second.push_back({A,unsigned(q>>58),ends(A)});
  }
  std::array<unsigned,4> O;unsigned l=0;
  for(unsigned e=0;e<7;e++)if(!F[e])O[l++]=e;assert(l==4);
  W Bcores=0,Bseeds=0,Btests=0,Bsteps=0,Brows=0,nopen=0,nyes=0;
  for(const auto &[u,M]:hardb){
   Brows+=M.size();
   if(dump){
    dump<<"bucket "<<id<<' '<<ell;for(auto a:G)dump<<' '<<a;dump<<' '<<u<<' '<<M.size()<<'\n';
    for(auto &m:M){dump<<m.p;for(auto a:m.X)dump<<' '<<a;dump<<'\n';}
   }
   const auto Z=solve(M,ell,{0,0,0},E,O,G,dec,pack,BUDGET);
   Bcores+=Z.cores;Bseeds+=Z.seeds;Btests+=Z.tests;Bsteps+=Z.steps;nopen+=Z.stop;nyes+=Z.yes;
   if(Z.yes){std::cerr<<"witness "<<id<<' '<<G[0]<<' '<<G[1]<<' '<<G[2];for(auto q:Z.gauge)std::cerr<<' '<<q;for(auto q:Z.eval)std::cerr<<' '<<q;for(auto d:Z.witness)std::cerr<<' '<<d[0]<<' '<<d[1];std::cerr<<'\n';}
  }
  passed+=nyes+nopen;
  std::cout<<id<<' '<<weight<<' '<<ell<<' '<<G[0]<<' '<<G[1]<<' '<<G[2]<<' '<<hard<<' '<<Brows<<' '<<Bseeds<<' '<<Bsteps<<' '<<Bcores<<' '<<Btests<<' '<<nyes<<' '<<nopen<<'\n'<<std::flush;
 }
 assert(cases);std::cerr<<"gauge triples "<<cases<<" passed "<<passed<<'\n';
}
