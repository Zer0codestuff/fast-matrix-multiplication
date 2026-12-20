#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <regex>
#include <string>
#include <tuple>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,20>P{},Q{};int r=0;void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}pair<U,U>solve(U a)const{U r=0;for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j],r^=Q[j];return {a,r};}U rem(U a)const{return solve(a).first;}};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using Perm=array<U,16>;using Key=tuple<U,U,W>;
vector<Perm>G;
Perm map4(array<U,4>c){Perm F{};for(U x=1;x<16;x++)F[x]=F[x&(x-1)]^c[__builtin_ctz(x)];return F;}
Perm inv(Perm G){Perm F{};for(U x=0;x<16;x++)F[G[x]]=x;return F;}
void init(){
 for(U a=1;a<8;a++)for(U b=1;b<8;b++)if(a!=b)for(U c=1;c<8;c++)if(c!=a&&c!=b&&c!=(a^b))for(U d=8;d<16;d++)G.push_back(map4({a,b,c,d}));
 assert(G.size()==1344);
}
struct Chart{
 array<U,16>C{},N{};vector<array<U,2>>D;
 U lines=0,n=0;Key key;uint64_t id;Perm F{},Finv{};
 Chart(const vector<array<U,2>>&V,uint64_t i):id(i){
  E L,E0,E1;for(auto [a,b]:V){L.ins(dy(a,b));if(b==1)E0.ins(a);}
  assert(E0.r==3&&L.r==13);
  array<U,4>K{};U j=0;for(U x:E0.P)if(x)K[j++]=x;
  for(U x=1;x<16;x++)if(E0.rem(x)){K[3]=x;break;}
  E1=E0;E1.ins(K[3]);assert(E1.r==4);
  Finv=map4(K);F=inv(Finv);
  for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(!L.rem(dy(a,b)))C[F[a]]|=1u<<b,D.push_back({F[a],b});
  n=D.size();assert(n==V.size());
  for(U a=1;a<16;a++)N[a]=__builtin_popcount(C[a])+1;
  for(size_t i=0;i<D.size();i++)for(size_t j=i+1;j<D.size();j++){
   auto x=D[i],y=D[j];if(x[0]==y[0]||x[1]==y[1])continue;
   array<U,2>z{x[0]^y[0],x[1]^y[1]};if(z<=x||z<=y)continue;
   if(C[z[0]]>>z[1]&1)++lines;
  }
  W k=~0ull;
  for(const auto&A:G){
   W z=0;for(U a=1;a<16;a++)z=(z<<3)|__builtin_ctz(N[A[a]]);
   k=min(k,z);
  }
  key={n,lines,k};
 }
};
uint64_t tA=0,tB=0;
array<U,5>WB{};Perm WA{};
bool finish(const Chart&X,const Chart&Y,const Perm&A,const E&Q,const E&T){
 if(Q.r==5){
  ++tB;
  for(U a=1;a<16;a++){
   U M=0;for(U t=X.C[a];t;t&=t-1){auto [r,v]=Q.solve(__builtin_ctz(t));assert(!r);M|=1u<<v;}
   if(M!=Y.C[A[a]])return false;
  }
  for(U i=0;i<5;i++)WB[i]=Q.solve(1u<<i).second;
  for(U a=0;a<16;a++)WA[a]=Y.Finv[A[X.F[a]]];
  return true;
 }
 U v=1;while(!Q.rem(v))v<<=1;
 for(U b=1;b<32;b++)if(T.rem(b)){
  E R=Q,U0=T;R.ins(v,b);U0.ins(b);if(finish(X,Y,A,R,U0))return true;
 }
 return false;
}
bool eq(const Chart&X,const Chart&Y){
 for(const auto&A:G){
  bool test=true;for(U a=1;a<16;a++)if(X.N[a]!=Y.N[A[a]]){test=false;break;}if(!test)continue;
  ++tA;E Q,T;Q.ins(1,1);T.ins(1);
  for(U a=1;a<16;a++)if(X.N[a]==2){U b=__builtin_ctz(X.C[a]),c=__builtin_ctz(Y.C[A[a]]);
   auto [u,v]=Q.solve(b);v^=c;
   if(!u){if(v){test=false;break;}}
   else{if(!T.rem(v)){test=false;break;}Q.ins(u,v);T.ins(v);}
  }
  if(test&&finish(X,Y,A,Q,T))return true;
 }
 return false;
}
int main(int argc,char**argv){
 init();bool witness=argc>1;string line;regex get("([0-9]+),([0-9]+)");uint64_t raw=0,unique=0;map<Key,vector<Chart>>Seen;
 while(getline(cin,line))if(line.starts_with("CLEAN13 ")){
  string text=line.substr(line.find(" ATOMS")+6);vector<array<U,2>>V;
  for(sregex_iterator i(text.begin(),text.end(),get),j;i!=j;i++)V.push_back({U(stoul((*i)[1])),U(stoul((*i)[2]))});
  Chart C(V,++raw);auto &M=Seen[C.key];bool dup=false;for(auto&D:M)if(eq(C,D)){
   dup=true;if(witness){cout<<"ISO "<<C.id<<' '<<D.id<<" A";for(U a:{1u,2u,4u,8u})cout<<' '<<WA[a];cout<<" B";for(U b:WB)cout<<' '<<b;cout<<'\n';}break;
  }
  if(!dup){++unique;M.push_back(C);if(witness)cout<<"REP "<<C.id<<'\n';else cout<<line<<'\n';}
 }
 cout<<"SUMMARY raw "<<raw<<" unique "<<unique<<" keys "<<Seen.size()<<" A-tests "<<tA<<" B-tests "<<tB<<endl;
}
