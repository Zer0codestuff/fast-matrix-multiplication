// Exact local triangle-network test: three distinct projected atoms in each
// tight triangle simultaneously obey all its neighboring triangle constraints.
#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <map>
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct R{unsigned a,b,c;};
std::array<R,7> F;
std::array<std::array<R,7>,36> G;
struct Lin{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 unsigned get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){assert(A[z]);x^=A[z];y^=T[z];}return y;}
};
U mat(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
unsigned occ(unsigned a,unsigned b){unsigned s=0;for(unsigned e=0;e<7;e++)s|=((__builtin_popcount(F[e].a&a)&1)&&(__builtin_popcount(F[e].b&b)&1))<<e;return s;}
struct Rect{std::array<unsigned,4>C;std::array<unsigned,2>A,B;};
using Tiles=std::array<W,6>;
struct Sig{Tiles M,T;};
W transpose(W X){W N=0;for(unsigned i=0;i<8;i++)for(unsigned j=0;j<8;j++)N|=((X>>(8*i+j))&1)<<(8*j+i);return N;}
W tile(const std::array<U,8>&X,const Rect &R){
 W m=0;
 for(unsigned i=0;i<2;i++)for(unsigned j=0;j<2;j++)for(unsigned k=0;k<4;k++)m|=W((X[R.C[2*i+j]]>>(4*k))&15)<<(8*(4*i+k)+4*j);
 return m;
}
bool bound(W x,unsigned k){Lin H;for(unsigned j=0;j<8;j++){H.add(x>>(8*j)&255);if(H.r>k)return false;}return true;}
bool joint(W a,W b,unsigned k){Lin H;for(unsigned j=0;j<8;j++){H.add((a>>(8*j)&255)|((b>>(8*j)&255)<<8));if(H.r>k)return false;}return true;}
#ifdef SHARED_ATOM
W atom(unsigned a,unsigned b){W x=0;for(unsigned i=0;i<8;i++)if(a>>i&1)x|=W(b)<<(8*i);return x;}
struct AtomAtlas{
 std::unordered_map<W,std::vector<U>> D;
 const std::vector<U>& at(W M,W T){
  auto it=D.find(M);if(it!=D.end())return it->second;
  Lin A,B;
  for(unsigned j=0;j<8;j++){A.add(M>>(8*j)&255);B.add(T>>(8*j)&255);}
  assert(A.r==B.r&&A.r<=3);
  std::vector<U>S;
  if(A.r==3){
   std::vector<unsigned> X{0},Y{0};
   for(auto a:A.A)if(a){auto Z=X;for(auto u:Z)X.push_back(u^a);}
   for(auto b:B.A)if(b){auto Z=Y;for(auto u:Z)Y.push_back(u^b);}
   for(unsigned a:Y)if(a)for(unsigned b:X)if(b&&bound(M^atom(a,b),2))S.push_back(a|(b<<8));
   std::sort(S.begin(),S.end());assert(S.size()==28);
  }
  return D.emplace(M,std::move(S)).first->second;
 }
};
struct Cons{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool insert(unsigned v,unsigned bit){while(v){auto i=31-__builtin_clz(v);if(!A[i]){A[i]=v;T[i]=bit;++r;return true;}v^=A[i];bit^=T[i];}return !bit;}
};
struct Group{unsigned i;std::vector<U>T;};
bool consistent(const Sig&A,const Sig&B,const std::vector<Rect>&R,AtomAtlas&Atlas){
 std::vector<Group> J;
 for(unsigned e=0;e<6;e++){
  const auto &u=Atlas.at(A.M[e],A.T[e]);const auto &v=Atlas.at(B.M[e],B.T[e]);
  if(u.empty()&&v.empty())continue;
  Group W{e,{}};
  if(!u.empty()&&!v.empty()){
   std::set_intersection(u.begin(),u.end(),v.begin(),v.end(),std::back_inserter(W.T));
  }else if(!u.empty()){
   for(auto w:u)if(bound(B.M[e]^atom(w&255,w>>8),2))W.T.push_back(w);
  }else{
   for(auto w:v)if(bound(A.M[e]^atom(w&255,w>>8),2))W.T.push_back(w);
  }
  if(W.T.empty())return false;
  J.push_back(std::move(W));
 }
 std::sort(J.begin(),J.end(),[](auto &a,auto &b){return a.T.size()<b.T.size();});
 auto go=[&](auto &self,unsigned d,Cons a,Cons b)->bool{
  if(d==J.size())return true;
  auto &T=J[d];auto &Q=R[T.i];
  for(unsigned w:T.T){
   auto u=a,v=b;bool ok=true;
   for(unsigned i=0;i<2&&ok;i++)for(unsigned j=0;j<4&&ok;j++){
    ok=u.insert(Q.A[i]<<(4*j),w>>(4*i+j)&1)&&v.insert(Q.B[i]<<(4*j),w>>(8+4*i+j)&1);
   }
   if(ok&&self(self,d+1,u,v))return true;
  }
  return false;
 };
 return go(go,0,Cons{},Cons{});
}
#endif

int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);W budget=argc==2?std::stoull(argv[1]):300000;
 rc3::load({"strassen_nested_quota3_rank3_outer_profile_wide_r1.txt","strassen_nested_quota3_rank3_outer_profile_wide_r2.txt","strassen_nested_quota3_rank3_outer_profile_wide_r3.txt"});
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 unsigned n;std::cin>>n;assert(n==36);for(auto &g:G)for(auto &t:g)std::cin>>t.a>>t.b>>t.c;
 std::map<unsigned,std::vector<unsigned>> codes;unsigned nc;std::cin>>nc;assert(nc==5);for(unsigned j=0;j<nc;j++){unsigned c,nc;std::cin>>c>>nc;auto &T=codes[c];for(unsigned v=0;v<nc;v++){unsigned u;std::cin>>u;assert(__builtin_popcount(u)==3);T.push_back(u);}}
 unsigned i;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,b0=0,b1=0,b2=0,no=0,skip=0,yes=0,linear_nodes=0,atlas_neg=0;
 while(std::cin>>i>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  W cand,r4;unsigned ns;std::cin>>cand>>r4>>ns;assert(cand&&ns);
  std::vector<std::pair<unsigned,std::vector<W>>> charts;W union0=0;
  for(unsigned j=0;j<ns;j++){
   unsigned c,n;std::cin>>c>>n;std::vector<W> U(n);
   for(W &u:U){std::cin>>u;for(unsigned j=0;j<codes.at(c).size();j++)union0|=W(1)<<(u>>(5*j)&31);}
   charts.emplace_back(c,std::move(U));
  }
  assert(!(union0&~cand) && !(union0&1));cand=union0;
  Lin H;for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(mat(F[e].c,__builtin_ctz(p)),1<<H.r);assert(H.r==5);
  const unsigned Ebits=(1<<E[0])|(1<<E[1])|(1<<E[2]);
  std::array<unsigned,4> empty{};unsigned rr=0;
  for(unsigned e=0;e<7;e++)if(!(Ebits>>e&1))empty[rr++]=e;assert(rr==4);
  std::vector<Rect> RR;
  for(unsigned t=0;t<16;t++)if(__builtin_popcount(t)==2){
   Lin A,B;std::vector<unsigned> X,Y;
   for(unsigned u=1;u<16;u++){
    bool okA=true,okB=true;
    for(unsigned e=0;e<4;e++)if(t>>e&1){if(__builtin_popcount(u&F[empty[e]].a)&1)okA=false;}else{if(__builtin_popcount(u&F[empty[e]].b)&1)okB=false;}
    if(okA&&A.add(u))X.push_back(u);if(okB&&B.add(u))Y.push_back(u);
   }
   assert(X.size()==2&&Y.size()==2);
   Rect Z;Z.A={X[0],X[1]};Z.B={Y[0],Y[1]};
   for(unsigned u=0;u<2;u++)for(unsigned v=0;v<2;v++){
    unsigned m=occ(X[u],Y[v]);assert(!(m&~Ebits));Z.C[2*u+v]=0;
    for(unsigned k=0;k<3;k++)Z.C[2*u+v]|=(m>>E[k]&1)<<k;
   }
   RR.push_back(Z);
  }
  assert(RR.size()==6);unsigned line=0;while(line<3&&rc3::Lines[line]!=E)++line;assert(line<3);
  const unsigned occu=foot[E[0]]|foot[E[1]]|foot[E[2]];assert(__builtin_popcount(occu)==3 && __builtin_popcount(foot[E[0]])+__builtin_popcount(foot[E[1]])+__builtin_popcount(foot[E[2]])==8);
  std::array<std::array<std::vector<U>,128>,3>L;
  std::array<std::vector<unsigned>,3>cols;
  for(unsigned e=0;e<3;e++){
   std::vector<unsigned> idx;
   for(unsigned p=foot[E[e]];p;p&=p-1){const auto j=__builtin_ctz(p);unsigned k=0;while(k<7&&G[g[e]][k].c!=j)++k;assert(k<7);idx.push_back(k);cols[e].push_back(H.get(mat(F[E[e]].c,j)));}
   for(unsigned w=0;w<128;w++){
    unsigned z=0;for(unsigned j=0;j<idx.size();j++)z|=(w>>idx[j]&1)<<j;
    U M=0;for(unsigned j=0;j<7;j++)if(w>>j&1)M^=mat(G[g[e]][j].a,G[g[e]][j].b);
    L[e][z].push_back(M);
   }
  }
  std::array<std::vector<Sig>,32> V;
  for(W v=cand;v;v&=v-1){
   const unsigned p=__builtin_ctzll(v);assert(0<p&&p<32);
   std::array<unsigned,3> sel{};
   for(unsigned e=0;e<3;e++)for(unsigned j=0;j<cols[e].size();j++)sel[e]|=(__builtin_popcount(p&cols[e][j])&1)<<j;
   std::set<Tiles> T;
   for(U x:L[0][sel[0]])for(U y:L[1][sel[1]])for(U z:L[2][sel[2]]){
    ++b0;
    const std::array<U,8>M{0,x,y,U(x^y),z,U(x^z),U(y^z),U(x^y^z)};Tiles S{};
    bool ok=true;for(unsigned j=0;j<6;j++){S[j]=tile(M,RR[j]);if(!bound(S[j],3)){ok=false;break;}}
    if(ok){if((sel[0]||sel[1]||sel[2])&&!rc3::covered(line,{x,y,z})){++atlas_neg;continue;}T.insert(S);}
   }
   for(auto &t:T){Tiles z;for(unsigned j=0;j<6;j++)z[j]=transpose(t[j]);V[p].push_back({t,z});}
  }
  AtomAtlas AA;
  std::array<std::array<std::set<W>,6>,32> blocks;
  std::array<std::array<std::vector<U>,6>,32> finite;
  std::array<std::array<std::unordered_map<U,bool>,6>,32> cache;
  for(W w=cand;w;w&=w-1){const auto p=__builtin_ctzll(w);
   for(unsigned e=0;e<6;e++){
    bool minimal_three=true;std::set<U> pool;
    for(auto &t:V[p])if(blocks[p][e].insert(t.M[e]).second){
     auto &a=AA.at(t.M[e],t.T[e]);if(a.empty())minimal_three=false;else pool.insert(a.begin(),a.end());
    }
    if(minimal_three)finite[p][e].assign(pool.begin(),pool.end());
   }
  }
  auto accept=[&](unsigned p,unsigned e,U a)->bool{
   if(!finite[p][e].empty())return std::binary_search(finite[p][e].begin(),finite[p][e].end(),a);
   auto &K=cache[p][e];auto it=K.find(a);if(it!=K.end())return it->second;
   const W z=atom(a&255,a>>8);bool ok=false;
   for(W w:blocks[p][e]){++b1;if(bound(w^z,2)){ok=true;break;}}
   K.emplace(a,ok);return ok;
  };
  struct Center{bool possible=false;std::array<std::vector<U>,3> dom;};
  std::map<std::array<unsigned,5>,Center> center_cache;
  auto central=[&](unsigned p,unsigned e,const std::array<unsigned,3> &N)->const Center&{
   auto K=std::array<unsigned,5>{p,e,N[0],N[1],N[2]};auto it=center_cache.find(K);if(it!=center_cache.end())return it->second;
   Center C;
   auto all=[&](unsigned n,U u){for(unsigned w=n;w;w&=w-1)if(!accept(__builtin_ctz(w),e,u))return false;return true;};
   std::array<std::set<U>,3> R;
   for(W x:blocks[p][e]){
    auto &S=AA.at(x,transpose(x));assert(S.size()==28);
    for(U u:S)if(all(N[0],u))for(U v:S)if(v!=u&&all(N[1],v)){
     ++b2;const W z=x^atom(u&255,u>>8)^atom(v&255,v>>8);
     if(!z||!bound(z,1))continue;
     unsigned a=0,b=0;for(unsigned r=0;r<8;r++)if(const unsigned t=(z>>(8*r))&255){a|=1<<r;b=t;}
     const U w=a|(b<<8);
     if(all(N[2],w)){C.possible=true;R[0].insert(u);R[1].insert(v);R[2].insert(w);}
    }
   }
   for(unsigned j=0;j<3;j++)C.dom[j].assign(R[j].begin(),R[j].end());
   return center_cache.emplace(K,std::move(C)).first->second;
  };
  for(auto [code,L]:charts){
   const auto &T=codes.at(code);std::cout<<i<<' '<<g[0]<<' '<<g[1]<<' '<<g[2]<<' '<<code;
   for(W enc:L){
    ++total;
    std::vector<unsigned> X; for(unsigned j=0;j<T.size();j++)X.push_back((enc>>(5*j))&31);
    bool ok=true;
    std::array<std::array<std::vector<U>,6>,9> D;
    for(unsigned j=0;j<T.size() && ok;j++){
     std::array<unsigned,3>N{},slot{};unsigned k=0;
     for(unsigned y=T[j];y;y&=y-1){const unsigned a=y&-y;for(unsigned v=0;v<T.size();v++)if(v!=j && (T[v]&a))N[k]|=1u<<X[v];slot[k]=__builtin_ctz(a);++k;}
     assert(k==3);
     std::array<unsigned,3> O{0,1,2};std::sort(O.begin(),O.end(),[&](auto a,auto b){return std::pair{__builtin_popcount(N[a]),N[a]}>std::pair{__builtin_popcount(N[b]),N[b]};});
     for(unsigned e=0;e<6 && ok;e++){
      if(blocks[X[j]][e].empty()){ok=false;break;}
      if(finite[X[j]][e].empty())continue; // a lower-rank choice remains; conservative
      const auto &C=central(X[j],e,{N[O[0]],N[O[1]],N[O[2]]});
      if(!C.possible){ok=false;break;}
      for(unsigned j=0;j<3 && ok;j++){
       auto &Q=D[slot[O[j]]][e];
       if(Q.empty())Q=C.dom[j];
       else{
        std::vector<U>T;std::set_intersection(Q.begin(),Q.end(),C.dom[j].begin(),C.dom[j].end(),std::back_inserter(T));
        Q=std::move(T);if(Q.empty())ok=false;
       }
      }
     }
    }
    for(unsigned v=0;v<9 && ok;v++){
     std::vector<Group> J;
     for(unsigned e=0;e<6;e++)if(!D[v][e].empty())J.push_back({e,D[v][e]});
     std::sort(J.begin(),J.end(),[](auto &a,auto &b){return a.T.size()<b.T.size();});
     W visited=0;
     auto go=[&](auto &self,unsigned d,Cons a,Cons b)->bool{
      ++linear_nodes;if(d==J.size())return true;
      if(++visited>budget){++skip;return true;} // permissive cutoff
      auto &J0=J[d];auto &Q=RR[J0.i];
      for(unsigned w:J0.T){
       auto u=a,v=b;bool ok=true;
       for(unsigned i=0;i<2&&ok;i++)for(unsigned j=0;j<4&&ok;j++)ok=u.insert(Q.A[i]<<(4*j),w>>(4*i+j)&1)&&v.insert(Q.B[i]<<(4*j),w>>(8+4*i+j)&1);
       if(ok&&self(self,d+1,u,v))return true;
      }
      return false;
     };
     if(!go(go,0,Cons{},Cons{}))ok=false;
    }
    if(ok){std::cout<<' '<<enc;++yes;}else ++no;
   }
   std::cout<<'\n';
  }
 }
 std::cerr<<"maps "<<total<<" block scans "<<b0<<" atom-neighbor scans "<<b1<<" central-atom pairs "<<b2<<" negative "<<no<<" positive "<<yes<<" linear nodes "<<linear_nodes<<" incomplete "<<skip<<" atlas rejections "<<atlas_neg<<'\n';
}
