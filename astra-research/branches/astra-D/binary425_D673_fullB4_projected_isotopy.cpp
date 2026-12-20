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
struct E{array<U,20>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U>solve(U a)const{U r=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,r};a^=P[j],r^=Q[j];}return {0,r};}
 U rem(U x)const{return solve(x).first;}
};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(4*i);return z;}
using T=array<U,16>;
vector<T>G;
void init(){
 for(U a=1;a<16;a++)for(U b=1;b<16;b++)if(a!=b)for(U c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))
 for(U d=1;d<16;d++)if(d!=a&&d!=b&&d!=c&&d!=(a^b)&&d!=(a^c)&&d!=(b^c)&&d!=(a^b^c)){
  T X{};for(U i=1;i<16;i++)X[i]=(i&1?a:0)^(i&2?b:0)^(i&4?c:0)^(i&8?d:0);G.push_back(X);
 }
 assert(G.size()==20160);
}
struct Chart{
 T N{},C{},F{};U id;W key=~0ull;string raw;
 Chart(string line,U id):id(id),raw(line){
  regex get("([0-9]+),([0-9]+)");string s=line.substr(line.find(" ATOMS")+6);E P;
  for(sregex_iterator i(s.begin(),s.end(),get),j;i!=j;i++){
   U a=stoul((*i)[1]),b=stoul((*i)[2]);P.ins(dy(a,b>>1));
  }assert(P.r==10);
  for(U a=1;a<16;a++)for(U b=1;b<16;b++)if(!P.rem(dy(a,b))){
   C[a]|=1u<<b;F[b]|=1u<<a;
  }
  for(U i=1;i<16;i++)N[i]=__builtin_ctz(__builtin_popcount(C[i])+1);
  for(const T&A:G){W x=0;for(U i=1;i<16;i++)x=(x<<3)|N[A[i]];key=min(key,x);}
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
bool eq(const Chart&X,const Chart&Y){
 for(const T&A:G){
  bool ok=true;for(U i=1;i<16;i++)if(X.N[i]!=Y.N[A[i]]){ok=false;break;}if(!ok)continue;
  ++at;T F{};for(U j=1;j<16;j++)for(U a=1;a<16;a++)if(X.F[j]>>a&1)F[j]|=1u<<A[a];
  if(finish(Y,A,F,E{},E{}))return true;
 }
 return false;
}
int main(){
 init();string l;U read=0,rep=0;map<W,vector<Chart>>Seen;
 while(getline(cin,l))if(l.starts_with("CLEAN14 ")){
  Chart X(l,++read);auto &Z=Seen[X.key];bool yes=false;
  for(auto&Y:Z)if(eq(X,Y)){
   cout<<"ISO "<<X.id<<' '<<Y.id<<" A";for(U i:{1u,2u,4u,8u})cout<<' '<<A0[i];cout<<" B";
   for(U i:{1u,2u,4u,8u})cout<<' '<<B0[i];cout<<'\n';yes=true;break;
  }
  if(!yes){Z.push_back(X);++rep;cout<<"REP "<<X.id<<'\n';}
 }
 cout<<"SUMMARY raw "<<read<<" reps "<<rep<<" keys "<<Seen.size()<<" A-tests "<<at<<" B-tests "<<bt<<endl;
}
