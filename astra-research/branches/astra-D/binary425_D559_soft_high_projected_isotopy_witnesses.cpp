#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,15>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=14;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
U pm(U a,U b){U z=0;for(int j=0;j<3;j++)if(a>>j&1)z|=b<<(5*j);return z;}
U sums(U p,U q){U z=0;for(U u=p;u;u&=u-1)for(U v=q;v;v&=v-1)z|=1u<<(__builtin_ctz(u)^__builtin_ctz(v));return z;}
struct Isom{array<U,8>A{};array<U,128>M{};};
vector<Isom>G;
void init(){
 for(U a=1;a<8;a++)for(U b=1;b<8;b++)for(U c=1;c<8;c++){E P;P.ins(a);P.ins(b);P.ins(c);if(P.r!=3)continue;
  Isom J;for(U u=1;u<8;u++)J.A[u]=(u&1?a:0)^(u&2?b:0)^(u&4?c:0);
  for(U u=1;u<128;u++)J.M[u]=J.M[u&(u-1)]^(1u<<(J.A[__builtin_ctz(u)+1]-1));G.push_back(J);
 }assert(G.size()==168);
}
struct Chart{
 array<U,8>C{};array<U,5>A{};array<char,128>rank{};
 string sig,text;uint64_t id=0;
 Chart(U v[5],int t,string text):text(text){
  array<U,10>a=t?array<U,10>{3,3,5,7,7,2,2,4,6,6}:array<U,10>{1,2,5,5,6,3,3,4,7,7};
  array<U,10>b{1,2,4,8,16,v[0],v[1],v[2],v[3],v[4]};
  E L;for(int j=0;j<10;j++)L.ins(pm(a[j],b[j]));assert(L.r==10);
  for(U x=1;x<8;x++)for(U y=0;y<32;y++)if(!L.rem(pm(x,y)))C[x]|=1u<<y;
  for(int j=0;j<5;j++)A[j]=a[j];
  array<U,128>T{};T[0]=1;rank[0]='0';for(U s=1;s<128;s++){T[s]=sums(T[s&(s-1)],C[__builtin_ctz(s)+1]);rank[s]='0'+__builtin_ctz(__builtin_popcount(T[s]));}
  sig=string(128,'9');for(auto &J:G){
   string q;for(U s=0;s<128;s++){q+=rank[J.M[s]];if(q[s]>sig[s]&&q.compare(0,s,sig,0,s)==0)break;}
   if(q.size()==128&&q<sig)sig=q;
  }
 }
};
uint64_t tests=0,affine=0;array<U,8> winA{};array<U,5> winB{};
bool searchB(U i,array<U,5>&B,E P,const Chart&F,const Chart&T,const Isom&g){
 if(i==5){
  ++tests;array<U,32>X{};for(U j=1;j<32;j++)X[j]=X[j&(j-1)]^B[__builtin_ctz(j)];
  for(U a=1;a<8;a++){
   U t=0;for(U u=F.C[a];u;u&=u-1)t|=1u<<X[__builtin_ctz(u)];
   if(t!=T.C[g.A[a]])return false;
  }
  winA=g.A;winB=B;return true;
 }
 for(U x=T.C[g.A[F.A[i]]]&~1u;x;x&=x-1){
  B[i]=__builtin_ctz(x);if(!P.rem(B[i]))continue;E Q=P;Q.ins(B[i]);
  if(searchB(i+1,B,Q,F,T,g))return true;
 }
 return false;
}
bool equivalent(const Chart&F,const Chart&T){
 for(const auto&g:G){
  bool ok=true;for(U x=0;x<128;x++)if(F.rank[x]!=T.rank[g.M[x]]){ok=false;break;}if(!ok)continue;++affine;
  array<U,5>B{};if(searchB(0,B,E{},F,T,g))return true;
 }
 return false;
}
int main(int argc,char**argv){
 init();int t=stoi(argv[1]);string line;uint64_t raw=0,unique=0;map<string,vector<Chart>>H;
 while(getline(cin,line))if(line.starts_with("PASS ")){
  U v[5];istringstream I(line.substr(5));for(int j=0;j<5;j++)I>>v[j];assert(I);++raw;Chart C(v,t,line);C.id=raw;
  auto&D=H[C.sig];bool dup=false;for(auto &R:D)if(equivalent(C,R)){dup=true;cout<<"ISO "<<C.id<<' '<<R.id<<" A "<<winA[1]<<' '<<winA[2]<<' '<<winA[4]<<" B";for(U b:winB)cout<<' '<<b;cout<<'\n';break;}
  if(!dup){++unique;D.push_back(C);cout<<"REP "<<C.id<<'\n';}
 }
 cout<<"SUMMARY raw "<<raw<<" unique "<<unique<<" signatures "<<H.size()<<" A-tests "<<affine<<" B-leaves "<<tests<<endl;
}
