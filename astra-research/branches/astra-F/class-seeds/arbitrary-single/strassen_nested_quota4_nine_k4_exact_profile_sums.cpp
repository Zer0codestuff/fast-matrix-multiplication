// Exact local triangle-network test: three distinct projected atoms in each
// tight triangle simultaneously obey all its neighboring triangle constraints.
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
struct Sig{Tiles M,T;W native;};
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
 std::map<unsigned,std::vector<unsigned>> codes;unsigned nc;std::cin>>nc;assert(nc==5);for(unsigned j=0;j<nc;j++){unsigned c,nc;std::cin>>c>>nc;auto &T=codes[c];for(unsigned v=0;v<nc;v++){unsigned u;std::cin>>u;assert(__builtin_popcount(u)==3);T.push_back(u);}}
 unsigned i;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,b0=0,b1=0,b2=0,no=0,skip=0,yes=0,linear_nodes=0;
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
   std::vector<std::pair<Tiles,W>> T;
   for(U x:L[0][sel[0]])for(U y:L[1][sel[1]])for(U z:L[2][sel[2]]){
    ++b0;
    const std::array<U,8>M{0,x,y,U(x^y),z,U(x^z),U(y^z),U(x^y^z)};Tiles S{};
    bool ok=true;for(unsigned j=0;j<6;j++){S[j]=tile(M,RR[j]);if(!bound(S[j],3)){ok=false;break;}}
    if(ok)T.emplace_back(S,W(x)|(W(y)<<16)|(W(z)<<32));
   }
   for(auto &[t,native]:T){Tiles z;for(unsigned j=0;j<6;j++)z[j]=transpose(t[j]);V[p].push_back({t,z,native});}
  }
  struct Pairs{bool complete=true;std::map<W,std::vector<std::pair<unsigned,unsigned>>> sum;};
  std::array<std::array<std::map<unsigned,bool>,32>,32> pred;
  auto accept=[&](unsigned p,unsigned q,unsigned i,unsigned j)->bool{
   if(p>q){std::swap(p,q);std::swap(i,j);}
   assert(p!=q && i<65536 && j<65536);const auto k=i|(j<<16);auto &K=pred[p][q];auto f=K.find(k);if(f!=K.end())return f->second;
   const auto &a=V[p][i],&b=V[q][j];bool ok=true;
   for(unsigned e=0;e<6;e++)if(!bound(a.M[e]^b.M[e],4)||!joint(a.M[e],b.M[e],5)||!joint(a.T[e],b.T[e],5)){ok=false;break;}
   K[k]=ok;return ok;
  };
  std::map<std::pair<unsigned,unsigned>,Pairs> P;
  auto get=[&](unsigned p,unsigned q)->const Pairs&{
   assert(p<q);const auto k=std::pair{p,q};auto f=P.find(k);if(f!=P.end())return f->second;
   Pairs A;const W n=W(V[p].size())*V[q].size();
   if(n>budget){A.complete=false;return P.emplace(k,std::move(A)).first->second;}
   for(unsigned i=0;i<V[p].size();i++)for(unsigned j=0;j<V[q].size();j++){
    ++b1;
    if(accept(p,q,i,j))A.sum[V[p][i].native^V[q][j].native].emplace_back(i,j);
   }
   return P.emplace(k,std::move(A)).first->second;
  };
  std::map<std::array<unsigned,4>,unsigned> done;
  for(auto [code,L]:charts){
   const auto &T=codes.at(code);std::cout<<i<<' '<<g[0]<<' '<<g[1]<<' '<<g[2]<<' '<<code;
   assert(code==16 && T.size()==6);std::vector<std::array<unsigned,4>> K4;
   for(unsigned w=1;w<64;w++)if(__builtin_popcount(w)==4){
    unsigned m=0,k0=0;std::array<unsigned,4> I{};
    for(unsigned a=0;a<6;a++)if(w>>a&1){m^=T[a];I[k0++]=a;}
    if(m)continue;
    bool ok=true;for(unsigned a=0;a<4;a++)for(unsigned b=a+1;b<4;b++)if(__builtin_popcount(T[I[a]]&T[I[b]])!=1)ok=false;
    if(ok)K4.push_back(I);
   }
   assert(K4.size()==1);
   for(W enc:L){
    ++total;
    std::array<unsigned,4> Q{};
    for(unsigned i=0;i<4;i++)Q[i]=enc>>(5*K4[0][i])&31;
    std::sort(Q.begin(),Q.end());assert(!(Q[0]^Q[1]^Q[2]^Q[3]));
    auto f=done.find(Q);unsigned status=0;
    if(f!=done.end())status=f->second;
    else{
     unsigned order=0;bool begin=false;W best=~W(0);
     for(unsigned j=1;j<=3;j++){
      const unsigned a=j==1?2:1,b=j==3?2:3;
      W k=W(V[Q[0]].size())*V[Q[j]].size(),l=W(V[Q[a]].size())*V[Q[b]].size();
      if(k>budget || l>budget)continue;
      if(k+l<best){best=k+l;order=j;begin=true;}
     }
     if(!begin){status=2;done[Q]=status;}
     else{
      const unsigned j=order,a=j==1?2:1,b=j==3?2:3;
      const auto &L=get(Q[0],Q[j]),&R=get(Q[a],Q[b]);assert(L.complete&&R.complete);
      W loops=0;
      for(auto &[z,A]:L.sum){
       auto it=R.sum.find(z);if(it==R.sum.end())continue;
       for(auto [k,l]:A)for(auto [m,n]:it->second){
        ++b2;
        if(++loops>budget){status=2;goto stop;}
        if(accept(Q[0],Q[a],k,m)&&accept(Q[0],Q[b],k,n)&&accept(Q[j],Q[a],l,m)&&accept(Q[j],Q[b],l,n)){status=1;goto stop;}
       }
      }
      stop:done[Q]=status;
     }
    }
    if(status){std::cout<<' '<<enc;++yes;if(status==2)++skip;}else ++no;
   }
   std::cout<<'\n';
  }
 }
 std::cerr<<"maps "<<total<<" block scans "<<b0<<" profile-pair scans "<<b1<<" exact equal-sum joins "<<b2<<" negative "<<no<<" positive "<<yes<<" incomplete "<<skip<<'\n';
}
