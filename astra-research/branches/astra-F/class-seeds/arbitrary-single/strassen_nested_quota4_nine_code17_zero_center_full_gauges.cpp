// Literal relaxed-zero central dyad, four full rank-two remainders in W*;
// retain one common physical inner gauge in every one of the seven leaves.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;using L7=std::array<U,7>;using Four=std::array<W,4>;
struct R{unsigned a,b,c;};
struct Lin{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
U mat(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
std::array<R,7>F;std::array<std::array<R,7>,36>G;
std::array<std::array<U,65536>,36>res{};
std::array<std::array<unsigned char,65536>,36>word{};
std::array<std::array<std::vector<U>,65536>,36> fibers;
std::array<W,65536> nat{};
struct Case {
 std::array<std::array<W,65536>,2> N{};W opt=0;int slot=-1;
};
std::map<unsigned,Case> BC;
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3)return 1;
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 unsigned n;std::cin>>n;assert(n==36);for(auto &g:G)for(auto &t:g)std::cin>>t.a>>t.b>>t.c;
 for(unsigned g=0;g<36;g++){
  Lin B;for(unsigned j=0;j<7;j++){const auto &t=G[g][j];assert(B.add(mat(t.a,t.b),1<<j));}
  for(unsigned x=0;x<65536;x++){const auto [r,p]=B.get(x);res[g][x]=r;word[g][x]=p;if(!r)nat[x]|=W(1)<<g;}
  for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++){U x=mat(a,b);fibers[g][res[g][x]].push_back(x);}
 }
 auto native_case=[&](unsigned f)->const Case&{
  auto it=BC.find(f);if(it!=BC.end())return it->second;
  assert(__builtin_popcount(f)<=1);const int s=f?__builtin_ctz(f):-1;
  auto &N=BC[f];N.slot=s;
  for(unsigned g=0;g<36;g++){
   unsigned j=0;if(s>=0){while(j<7&&G[g][j].c!=unsigned(s))++j;if(j==7)continue;}
   N.opt|=W(1)<<g;
   for(unsigned q=0;q<128;q++){
    U x=0;for(unsigned k=0;k<7;k++)if(q>>k&1)x^=mat(G[g][k].a,G[g][k].b);
    if(s<0){N.N[0][x]|=W(1)<<g;N.N[1][x]|=W(1)<<g;}
    else N.N[q>>j&1][x]|=W(1)<<g;
   }
  }
  return N;
 };
 std::ifstream Src(argv[1]);std::vector<L7> atlas;L7 X;
 while(Src>>X[0]>>X[1]>>X[2]>>X[3]>>X[4]>>X[5]>>X[6])atlas.push_back(X);
 assert(atlas.size()==2069925);
 std::ifstream I(argv[2]);unsigned id;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,no=0,b0=0,b1=0,b2=0,nchart=0,noch=0,skip=0;
 while(I>>id>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  unsigned ns;I>>ns;assert(ns);std::vector<uint32_t> charts(ns);uint32_t universe=0;for(auto &u:charts){I>>u;assert(__builtin_popcount(u)==4);universe|=u;}
  Lin H;std::array<unsigned,4> O;for(unsigned e=0,j=0;e<7;e++)if(std::find(E.begin(),E.end(),e)==E.end())O[j++]=e;
  for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(mat(F[e].c,__builtin_ctz(p)),1<<H.r);assert(H.r==5);
  std::array<std::array<U,128>,3> pack{};std::vector<unsigned> coords;
  for(unsigned e=0;e<3;e++){
   unsigned off=coords.size();std::vector<unsigned>P;
   for(unsigned p=foot[E[e]];p;p&=p-1){const auto j=__builtin_ctz(p);auto f=std::find_if(G[g[e]].begin(),G[g[e]].end(),[&](const auto&t){return t.c==j;});assert(f!=G[g[e]].end());P.push_back(f-G[g[e]].begin());coords.push_back(H.get(mat(F[E[e]].c,j)).second);}
   for(unsigned u=0;u<128;u++)for(unsigned j=0;j<P.size();j++)pack[e][u]|=(u>>P[j]&1)<<(off+j);
  }
  std::array<uint32_t,1024> cov{};std::array<std::array<unsigned,4>,32> oc{};
  std::array<const Case*,4> N{};for(unsigned j=0;j<4;j++)N[j]=&native_case(foot[O[j]]);
  for(unsigned j=0;j<32;j++)if(universe>>j&1){
   unsigned u=0;for(unsigned p=0;p<coords.size();p++)u|=(__builtin_popcount(j&coords[p])&1)<<p;cov[u]|=uint32_t(1)<<j;
   for(unsigned v=0;v<4;v++)if(foot[O[v]])oc[j][v]=__builtin_popcount(j&H.get(mat(F[O[v]].c,__builtin_ctz(foot[O[v]]))).second)&1;
  }
  std::map<unsigned,std::map<unsigned,std::vector<Four>>> domain;
  for(auto &Q:atlas){
   unsigned bad=0,hpos=0,raw=0;
   for(unsigned e=0;e<3;e++){
    if(res[g[e]][Q[E[e]]]){++bad;hpos=e;}
    raw|=pack[e][word[g[e]][Q[E[e]]]];
   }
   if(bad>1)continue;++b0;
   std::array<W,4> base{};unsigned bo=0,opos=0;
   for(unsigned j=0;j<4;j++){base[j]=nat[Q[O[j]]]&N[j]->opt;if(!base[j]){++bo;opos=j;}}
   if(bo>1||(bad&&bo))continue;
   auto push=[&](unsigned loc,U x,unsigned v){
    const unsigned key=(loc<<16)|x;uint32_t cv=cov[v];
    for(;cv;cv&=cv-1){
     const unsigned j=__builtin_ctz(cv);Four M{};bool ok=true;
     for(unsigned o=0;o<4;o++){
      U z=Q[O[o]];if(O[o]==loc)z^=x;
      M[o]=N[o]->N[oc[j][o]][z];if(O[o]==loc)M[o]&=~nat[x];
      if(!M[o]){ok=false;break;}
     }
     if(ok){domain[key][j].push_back(M);++b2;}
    }
   };
   if(bad){
    if(!bo){const unsigned loc=E[hpos],h=g[hpos];
     for(U x:fibers[h][res[h][Q[loc]]]){++b1;push(loc,x,raw^pack[hpos][word[h][x]]);}
    }
   }else if(cov[raw])for(unsigned o=0;o<4;o++){
    if(bo&&o!=opos)continue;
    const unsigned loc=O[o];std::set<U> P;
    for(W gg=N[o]->opt&~nat[Q[loc]];gg;gg&=gg-1){unsigned h=__builtin_ctzll(gg);assert(res[h][Q[loc]]);for(U x:fibers[h][res[h][Q[loc]]])P.insert(x);}
    for(U x:P){++b1;push(loc,x,raw);}
   }
  }
  for(auto &[x,V]:domain)for(auto &[j,S]:V){std::sort(S.begin(),S.end());S.erase(std::unique(S.begin(),S.end()),S.end());}
  std::cout<<id<<' '<<g[0]<<' '<<g[1]<<' '<<g[2];W local=0;
  for(uint32_t c:charts){
   ++nchart;bool ok=false;
   for(auto &[x,V]:domain){
    if(V.size()<4)continue;std::vector<const std::vector<Four>*> C;
    for(uint32_t t=c;t;t&=t-1){auto f=V.find(__builtin_ctz(t));if(f==V.end())break;C.push_back(&f->second);}
    if(C.size()!=4)continue;
    std::sort(C.begin(),C.end(),[](auto a,auto b){return a->size()<b->size();});W nodes=0;
    auto go=[&](auto &self,unsigned d,Four G)->bool{
     if(d==4)return true;
     if(++nodes>200000){++skip;return true;}
     for(auto q:*C[d]){bool good=true;for(unsigned j=0;j<4;j++)if(!(q[j]&=G[j])){good=false;break;}if(good&&self(self,d+1,q))return true;}
     return false;
    };
    if(go(go,0,Four{~W(0),~W(0),~W(0),~W(0)})){ok=true;break;}
   }
   if(ok){std::cout<<' '<<c;++local;}else ++noch;
  }
  std::cout<<'\n';++total;no+=!local;
 }
 std::cerr<<"tuples "<<total<<" excluded "<<no<<" charts "<<nchart<<" chart negatives "<<noch<<" full atlas eligible "<<b0<<" center attempts "<<b1<<" valid full tuples "<<b2<<" incomplete "<<skip<<'\n';
}
