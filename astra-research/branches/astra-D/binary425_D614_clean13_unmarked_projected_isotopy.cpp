#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <string>
#include <tuple>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,15>P{},Q{};int r=0;void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}pair<U,U>solve(U a)const{U r=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,r};a^=P[j],r^=Q[j];}return {0,r};}U rem(U a)const{return solve(a).first;}};
U dy(U a,U b){U z=0;for(U i=0;i<3;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using Perm=array<U,8>;
vector<Perm>G,GI;
void init(){
 for(U a=1;a<8;a++)for(U b=1;b<8;b++)if(a!=b)for(U c=1;c<8;c++)if(c!=a&&c!=b&&c!=(a^b)){
  Perm F{},I{};for(U x=1;x<8;x++)F[x]=(x&1?a:0)^(x&2?b:0)^(x&4?c:0),I[F[x]]=x;G.push_back(F);GI.push_back(I);
 }assert(G.size()==168);
}
struct Sig{U q;vector<U>can;};
unordered_map<U,Sig>Sigs;
Sig&sig(const array<U,8>&dims){
 U q=0;for(U i=1;i<8;i++)q|=dims[i]<<(3*(i-1));
 auto [it,new0]=Sigs.try_emplace(q);auto &Z=it->second;if(!new0)return Z;
 Z.q=~0u;
 for(U i=0;i<168;i++){
  U x=0;for(U a=1;a<8;a++)x|=dims[a]<<(3*(G[i][a]-1));
  if(x<Z.q){Z.q=x;Z.can.clear();}if(x==Z.q)Z.can.push_back(i);
 }
 return Z;
}
using Key=pair<U,W>;
struct Chart{
 array<U,8>C{},N{};array<U,32>sigB{};vector<U>T;
 string raw;Key key;uint64_t id;
 Chart(string line,uint64_t i):raw(line),id(i){
  E L;const char*s=line.c_str()+5;
  auto read=[&](){U x=0;while(*s==' ')++s;while(*s>='0'&&*s<='9')x=x*10+(*s++-'0');assert(x);return x;};
  for(int j=0;j<11;j++){U a=read(),b=read();L.ins(dy(a,b));}assert(L.r==11);
  for(U a=1;a<8;a++)for(U b=1;b<32;b++)if(!L.rem(dy(a,b)))C[a]|=1u<<b;
  for(U a=1;a<8;a++)for(U b=1;b<32;b++)if(C[a]>>b&1)sigB[b]|=1u<<a;
  for(U a=1;a<8;a++)N[a]=__builtin_ctz(__builtin_popcount(C[a])+1);
  auto &P=sig(N);W k=~0ull;array<array<U,8>,8>D{};
  for(U a=1;a<8;a++)for(U b=1;b<a;b++)D[a][b]=D[b][a]=__builtin_ctz(__builtin_popcount(C[a]&C[b])+1);
  for(U j:P.can){
   const auto &F=GI[j];W t=0;
   for(U a=1;a<8;a++)for(U b=1;b<a;b++)t=(t<<3)|D[F[a]][F[b]];
   if(t<k){k=t;T.clear();}if(t==k)T.push_back(j);
  }
  key={P.q,k};
 }
};
uint64_t tA=0,tB=0;
array<U,5>WB{};Perm WA{};
bool finish(const Chart&Y,const Perm&A,const array<U,32>&P,const E&Q,const E&T){
 U v=0,choices=0,unseen=0;array<U,256>M{};
 for(U b=1;b<32;b++)if(T.rem(b))M[Y.sigB[b]]|=1u<<b;
 for(U x=1;x<32;x++){
   const auto [z,b]=Q.solve(x);
   if(!z){if(P[x]!=Y.sigB[b])return false;}
   else{
     U O=M[P[x]];if(!O)return false;
     const auto n=__builtin_popcount(O);
     if(!v||n<__builtin_popcount(choices))v=x,choices=O;
   }
 }
 if(!v){
  assert(Q.r==5);++tB;
  for(U i=0;i<5;i++)WB[i]=Q.solve(1u<<i).second;
  WA=A;return true;
 }
 for(U w=choices;w;w&=w-1){
  const U b=__builtin_ctz(w);
  E R=Q,U0=T;R.ins(v,b);U0.ins(b);if(finish(Y,A,P,R,U0))return true;
 }
 return false;
}
bool eq(const Chart&X,const Chart&Y){
 for(U i:X.T)for(U j:Y.T){
  Perm A{};for(U a=1;a<8;a++)A[a]=GI[j][G[i][a]];
  ++tA;E Q,T;bool test=true;
  // Singleton A fibres, and singleton intersections of two A fibres, pin B images.
  auto add=[&](U x,U y){
   const auto[b,c]=Q.solve(x);
   if(!b)return y==c;
   if(!T.rem(y^c))return false;
   Q.ins(b,y^c);T.ins(y^c);return true;
  };
  for(U a=1;a<8&&test;a++){
   if(X.N[a]==1)test=add(__builtin_ctz(X.C[a]),__builtin_ctz(Y.C[A[a]]));
   for(U b=1;b<a&&test;b++){
    U z=X.C[a]&X.C[b],w=Y.C[A[a]]&Y.C[A[b]];
    if(z&&!(z&(z-1)))test=add(__builtin_ctz(z),__builtin_ctz(w));
   }
  }
  if(test){
   array<U,32>P{};for(U b=1;b<32;b++)for(U a=1;a<8;a++)if(X.sigB[b]>>a&1)P[b]|=1u<<A[a];
   if(finish(Y,A,P,Q,T))return true;
  }
 }
 return false;
}
int main(int argc,char**argv){
 init();string line;uint64_t raw=0,unique=0;map<Key,vector<Chart>>Seen;
 while(getline(cin,line))if(line.starts_with("PASS ")){
  Chart C(line,++raw);auto &M=Seen[C.key];bool dup=false;for(auto&D:M)if(eq(C,D)){
   dup=true;cout<<"ISO "<<C.id<<' '<<D.id<<" A";for(U a:{1u,2u,4u})cout<<' '<<WA[a];cout<<" B";for(U b:WB)cout<<' '<<b;cout<<'\n';break;
  }
  if(!dup){++unique;M.push_back(C);cout<<"REP "<<C.id<<' '<<line<<'\n';}
  if(raw%8192==0)cerr<<"progress "<<raw<<" reps "<<unique<<" keys "<<Seen.size()<<" A-tests "<<tA<<" B-tests "<<tB<<endl;
 }
 cout<<"SUMMARY raw "<<raw<<" unique "<<unique<<" keys "<<Seen.size()<<" A-tests "<<tA<<" B-tests "<<tB<<endl;
}
