// Necessary joint two-triangle correction test. The triangles meet in one exterior,
// so their sum uses four dyads and their concatenated row and column ranks are <=5.
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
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
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 unsigned n;std::cin>>n;assert(n==36);for(auto &g:G)for(auto &t:g)std::cin>>t.a>>t.b>>t.c;
 unsigned i;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,b0=0,b1=0,b2=0,no=0,skip=0,yes=0;
 while(std::cin>>i>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  W cand,r4;unsigned ns;std::cin>>cand>>r4>>ns;assert(cand&&ns);
  std::vector<uint32_t> charts(ns);uint32_t union0=0;for(auto &u:charts){std::cin>>u;assert(__builtin_popcount(u)>=3&&__builtin_popcount(u)<=4);union0|=u;}
  assert(!(union0&~cand));cand=union0;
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
  assert(RR.size()==6);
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
    if(ok)T.insert(S);
   }
   for(auto &t:T){Tiles z;for(unsigned j=0;j<6;j++)z[j]=transpose(t[j]);V[p].push_back({t,z});}
  }
  AtomAtlas AA;
  std::array<std::array<std::set<W>,6>,32> blocks;
  std::array<std::array<std::vector<U>,6>,32> finite;
  std::array<std::array<std::unordered_map<U,bool>,6>,32> cache;
  for(W w=cand;w;w&=w-1){const auto p=__builtin_ctz(w);
   for(unsigned e=0;e<6;e++){
    bool minimal_three=true;std::set<U> pool;
    for(auto &t:V[p])if(blocks[p][e].insert(t.M[e]).second){
     auto &a=AA.at(t.M[e],t.T[e]);if(a.empty())minimal_three=false;else pool.insert(a.begin(),a.end());
    }
    if(minimal_three)finite[p][e].assign(pool.begin(),pool.end());
   }
  }
  std::cout<<i<<' '<<g[0]<<' '<<g[1]<<' '<<g[2];W local=0,nopen=0;
  for(uint32_t chart:charts){
   ++b2;
   bool ok=true;std::vector<unsigned> set;
   for(uint32_t q=chart;q;q&=q-1){const auto p=__builtin_ctz(q);if(V[p].empty()){ok=false;break;}set.push_back(p);}
   if(!ok){++no;continue;}
   std::vector<Group> J;
   for(unsigned e=0;e<6;e++){
    unsigned best=0;
    for(auto p:set)if(!finite[p][e].empty()&&(!best||finite[p][e].size()<finite[best][e].size()))best=p;
    if(!best)continue;
    Group C{e,{}};
    for(U a:finite[best][e]){
     bool accept=true;
     for(auto p:set)if(p!=best){
      if(!finite[p][e].empty()){if(!std::binary_search(finite[p][e].begin(),finite[p][e].end(),a)){accept=false;break;}continue;}
      auto &d=cache[p][e];auto f=d.find(a);bool z=false;
      if(f!=d.end())z=f->second;else{
       const W B=atom(a&255,a>>8);
       for(const W x:blocks[p][e]){++b1;if(bound(x^B,2)){z=true;break;}}
       d.emplace(a,z);
      }
      if(!z){accept=false;break;}
     }
     if(accept)C.T.push_back(a);
    }
    if(C.T.empty()){ok=false;break;}
    J.push_back(std::move(C));
   }
   if(!ok){++no;continue;}
   std::sort(J.begin(),J.end(),[](auto &a,auto &b){return a.T.size()<b.T.size();});
   W v0=0;bool incomplete=false;
   auto go=[&](auto &self,unsigned d,Cons a,Cons b)->bool{
    if(d==J.size())return true;
    if(++v0>budget){incomplete=true;return true;}
    auto &T=J[d];auto &Q=RR[T.i];
    for(unsigned w:T.T){
     auto u=a,v=b;bool ok=true;
     for(unsigned i=0;i<2&&ok;i++)for(unsigned j=0;j<4&&ok;j++)ok=u.insert(Q.A[i]<<(4*j),w>>(4*i+j)&1)&&v.insert(Q.B[i]<<(4*j),w>>(8+4*i+j)&1);
     if(ok&&self(self,d+1,u,v))return true;
    }
    return false;
   };
   if(go(go,0,Cons{},Cons{})){
    std::cout<<' '<<chart;
    if(incomplete)++skip;else ++yes;
   }else ++no;
  }
  std::cout<<'\n';++total;
 }
 std::cerr<<"tuples "<<total<<" block scans "<<b0<<" pair scans "<<b1<<" star covariance charts "<<b2<<" negative "<<no<<" positive "<<yes<<" incomplete "<<skip<<'\n';
}
