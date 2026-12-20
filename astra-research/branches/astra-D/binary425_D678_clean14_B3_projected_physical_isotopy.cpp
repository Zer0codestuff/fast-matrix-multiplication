#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <set>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,20>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U>solve(U a)const{U r=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,r};a^=P[j],r^=Q[j];}return {0,r};}
 U rem(U x)const{return solve(x).first;}
};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(4*i);return z;}
using T=array<U,16>;
vector<array<U,3>> Lines;
void init(){
 for(U a=1;a<16;a++)for(U b=a+1;b<16;b++)if(b<(a^b))Lines.push_back({a,b,a^b});
 assert(Lines.size()==35);
}
array<U,16> keyspace(E L){
 assert(L.r==11);for(U j=0;j<16;j++)if(L.P[j])for(U i=j+1;i<16;i++)if(L.P[i]>>j&1)L.P[i]^=L.P[j];
 array<U,16>out{};copy_n(L.P.begin(),16,out.begin());return out;
}
struct Chart{
 T N{},C{},F{};U id;vector<U>key;
 Chart(E P,U id):id(id){
  assert(P.r==11);
  for(U a=1;a<16;a++)for(U b=1;b<16;b++)if(!P.rem(dy(a,b))){
   C[a]|=1u<<b;F[b]|=1u<<a;
  }
  T K{};
  for(U i=1;i<16;i++)N[i]=__builtin_ctz(__builtin_popcount(C[i])+1),K[i]=__builtin_ctz(__builtin_popcount(F[i])+1);
  auto keyAdd=[&](const T&H){
   vector<U>V;
   for(U x=1;x<16;x++)V.push_back(H[x]);
   sort(V.begin(),V.end());key.insert(key.end(),V.begin(),V.end());V.clear();
   for(auto [a,b,c]:Lines){array<U,3>t{H[a],H[b],H[c]};sort(t.begin(),t.end());V.push_back(t[0]+5*t[1]+25*t[2]);}
   sort(V.begin(),V.end());key.insert(key.end(),V.begin(),V.end());
  };
  keyAdd(N);keyAdd(K);
  vector<U>ij;
  for(U a=1;a<16;a++)for(U b=C[a];b;b&=b-1)ij.push_back(N[a]+5*K[__builtin_ctz(b)]);
  sort(ij.begin(),ij.end());key.insert(key.end(),ij.begin(),ij.end());
 }
};
T A0,B0;uint64_t at=0,bt=0;
bool finish(const Chart&Y,const T&A,const T&F,const E&Q,const E&R){
 ++bt;U v=0,mask=0;
 for(U x=1;x<16;x++){
  const auto[z,b]=Q.solve(x);
  if(!z){if(F[x]!=Y.F[b])return false;}
  else{
   U c=0;for(U b=1;b<16;b++)if(F[x]==Y.F[b]&&R.rem(b))c|=1u<<b;
   if(!c)return false;
   if(!v||__builtin_popcount(c)<__builtin_popcount(mask))v=x,mask=c;
  }
 }
 if(!v){assert(Q.r==4);A0=A;for(U i=1;i<16;i++)B0[i]=Q.solve(i).second;return true;}
 for(U x=mask;x;x&=x-1){
  U b=__builtin_ctz(x);E J=Q,K=R;J.ins(v,b);K.ins(b);if(finish(Y,A,F,J,K))return true;
 }
 return false;
}
bool afinish(const Chart&X,const Chart&Y,const E&Q,const E&R){
 if(Q.r==4){
  ++at;T A{},F{};for(U i=1;i<16;i++)A[i]=Q.solve(i).second;
  for(U j=1;j<16;j++)for(U a=1;a<16;a++)if(X.F[j]>>a&1)F[j]|=1u<<A[a];
  return finish(Y,A,F,E{},E{});
 }
 U v=0,mask=0;
 for(U a=1;a<16;a++)if(Q.rem(a)){
  U M=0;
  for(U b=1;b<16;b++)if(R.rem(b)&&X.N[a]==Y.N[b])M|=1u<<b;
  if(!M)return false;
  if(!v||__builtin_popcount(M)<__builtin_popcount(mask))v=a,mask=M;
 }
 for(U l=mask;l;l&=l-1){
  U w=__builtin_ctz(l);E J=Q,K=R;J.ins(v,w);K.ins(w);
  bool ok=true;for(U a=1;a<16;a++){
   auto [r,b]=J.solve(a);if(!r&&X.N[a]!=Y.N[b]){ok=false;break;}
  }
  if(ok&&afinish(X,Y,J,K))return true;
 }
 return false;
}
int main(){
 init();string l;U read=0,rep=0,rref=0,dup=0;
 map<vector<U>,vector<Chart>>Seen;
 map<array<U,16>,U>spaces;
 while(getline(cin,l))if(l.starts_with("PASS ")){
  ++read;istringstream I(l.substr(5));E P;
  for(int j=0;j<11;j++){U a,b;I>>a>>b;assert(a&&b&&a<16&&b<16);P.ins(dy(a,b));}
  assert(P.r==11);auto [it,newspace]=spaces.try_emplace(keyspace(P),read);
  if(!newspace){++dup;cout<<"DUP "<<read<<' '<<it->second<<'\n';continue;}
  ++rref;Chart X(P,read);auto &Z=Seen[X.key];bool yes=false;
  for(auto&Y:Z)if(afinish(X,Y,E{},E{})){
   cout<<"ISO "<<X.id<<' '<<Y.id<<" A";for(U i:{1u,2u,4u,8u})cout<<' '<<A0[i];cout<<" B";
   for(U i:{1u,2u,4u,8u})cout<<' '<<B0[i];cout<<'\n';yes=true;break;
  }
  if(!yes){Z.push_back(X);++rep;cout<<"REP "<<X.id<<' '<<l<<'\n';}
 }
 cout<<"SUMMARY raw "<<read<<" rref "<<rref<<" dup "<<dup<<" reps "<<rep<<" keys "<<Seen.size()<<" A-tests "<<at<<" B-tests "<<bt<<endl;
}
