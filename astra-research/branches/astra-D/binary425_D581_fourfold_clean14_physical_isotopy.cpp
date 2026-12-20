#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <regex>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,20>P{},Q{};int r=0;void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}pair<U,U>solve(U a)const{U r=0;for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j],r^=Q[j];return {a,r};}U rem(U a)const{return solve(a).first;}};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using Perm=array<U,16>;
vector<Perm>G;
void init(){
 for(U a=2;a<16;a++)for(U b=1;b<16;b++)if(b!=1&&b!=a&&b!=(a^1))for(U c=1;c<16;c++){
  E P;P.ins(1);P.ins(a);P.ins(b);P.ins(c);if(P.r!=4)continue;
  Perm X{};for(U v=1;v<16;v++)X[v]=(v&1?1:0)^(v&2?a:0)^(v&4?b:0)^(v&8?c:0);G.push_back(X);
 }assert(G.size()==1344);
}
struct Chart{
 array<U,16>C{},N{};vector<array<U,2>>D;
 U lines=0,n=0;W key=0;uint64_t id;
 Chart(const E&L,uint64_t i):id(i){
  for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(!L.rem(dy(a,b)))C[a]|=1u<<b,D.push_back({a,b});
  for(U a=1;a<16;a++)N[a]=__builtin_popcount(C[a])+1;
  assert(N[1]==16);for(U a=2;a<16;a++)assert(N[a]<16);
  n=D.size();if(n<16)return;
  for(size_t i=0;i<D.size();i++)for(size_t j=i+1;j<D.size();j++){
   auto x=D[i],y=D[j];if(x[0]==y[0]||x[1]==y[1])continue;
   array<U,2>z{x[0]^y[0],x[1]^y[1]};if(z<=y)continue;
   if(C[z[0]]>>z[1]&1)++lines;
  }
  if(lines<8)return;
  key=~0ull;
  for(const auto&A:G){
   W z=0;for(U a=1;a<16;a++)z=(z<<3)|__builtin_ctz(N[A[a]]);
   key=min(key,z);
  }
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
  for(U i=0;i<5;i++)WB[i]=Q.solve(1u<<i).second;WA=A;return true;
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
  ++tA;E Q,T;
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
 init();bool witness=argc>1;string line;regex nums("[0-9]+");uint64_t raw=0,large=0,unique=0;map<W,vector<Chart>>Seen;
 while(getline(cin,line))if(line.starts_with("CLEAN6_FIBRE4 ")){
  string text=line.substr(line.find("ghost ")+6);text=text.substr(0,text.find(" HIGH"));vector<U>V;
  for(sregex_iterator i(text.begin(),text.end(),nums),j;i!=j;i++)V.push_back(stoul(i->str()));
  assert(V.size()==34);E T;
  for(int j=0;j<4;j++)T.ins(dy(1,V[j]));
  for(int j=4;j<34;j+=3)T.ins(dy(V[j]<<1,V[j+1])^dy(1,V[j+2]));
  assert(T.r==14);Chart C(T,++raw);if(C.n<16||C.lines<8)continue;++large;
  auto &M=Seen[C.key];bool dup=false;for(auto&D:M)if(eq(C,D)){
   dup=true;if(witness){cout<<"ISO "<<C.id<<' '<<D.id<<" A";for(U a:{1u,2u,4u,8u})cout<<' '<<WA[a];cout<<" B";for(U b:WB)cout<<' '<<b;cout<<'\n';}break;
  }
  if(!dup){++unique;M.push_back(C);if(witness)cout<<"REP "<<C.id<<'\n';
  else{cout<<"CLEAN14 "<<C.id<<" LINES "<<C.lines<<" ATOMS";for(auto [a,b]:C.D)cout<<' '<<a<<','<<b;cout<<'\n';}}
 }
 cout<<"SUMMARY raw "<<raw<<" large "<<large<<" unique "<<unique<<" keys "<<Seen.size()<<" A-tests "<<tA<<" B-tests "<<tB<<endl;
}
