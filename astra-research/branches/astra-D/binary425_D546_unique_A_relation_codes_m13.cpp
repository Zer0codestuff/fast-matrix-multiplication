#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std; using U=uint32_t;
struct E{array<U,16>P{};int r=0;
 void ins(U x){while(x){int j=31-__builtin_clz(x);if(P[j])x^=P[j];else{P[j]=x;++r;return;}}}
 U rem(U x)const{for(int j=15;j>=0;j--)if(x>>j&1)x^=P[j];return x;}
};

const U N=1u<<13;vector<U>can(N,N);
array<U,4>phi{};
void setup(){
 for(U a=1;a<=13;a++)for(int j=0;j<4;j++)if(a>>j&1)phi[j]|=1u<<(a-1);
 U count=0;
 for(U a=1;a<16;a++)for(U b=1;b<16;b++)if(a!=b)for(U c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))for(U d=1;d<16;d++){
  E P;P.ins(a);P.ins(b);P.ins(c);P.ins(d);if(P.r!=4)continue;
  U h=a^b^c^d,h2=b^c^d;if(!((h==14&&h2==15)||(h==15&&h2==14)))continue;++count;
  array<U,13>F{};
  for(U x=1;x<=13;x++){
   U y=(x&1?a:0)^(x&2?b:0)^(x&4?c:0)^(x&8?d:0);assert(y&&y<=13);F[x-1]=1u<<(y-1);
  }
  vector<U>T(N);for(U x=1;x<N;x++){T[x]=T[x&(x-1)]^F[__builtin_ctz(x)];can[x]=min(can[x],T[x]);}
 }assert(count==192);
}
bool valid(U p){
 const int w=__builtin_popcount(p);if(w<3||w==4||w==5)return false;
 E A;for(U u=p;u;u&=u-1)A.ins(__builtin_ctz(u)+1);
 if(w==3)return A.r==2;
 if(w==6&&A.r==4)return false;
 return true;
}
bool force(E&L,array<U,14>&B){
 while(true){
  if(L.r>8)return false;
  for(int j=1;j<=13;j++){B[j]=L.rem(1u<<(j-1));if(!B[j])return false;}
  bool change=false;
  for(U u=1;u<=13&&!change;u++)for(U v=u+1;v<=13;v++)if(B[u]==B[v]){
   if((u^v)>13)return false;
   U z=B[u]^B[u^v];if(z){L.ins(z);change=true;break;}
  }
  if(!change)break;
 }
 for(U a=1;a<16;a++){E P;for(U j=1;j<=13;j++)if(__builtin_parity(a&j))P.ins(B[j]);if(P.r<5)return false;}
 return true;
}
int main(){
 setup();map<int,uint64_t>H;uint64_t charts=0,formal=0;
 for(U p=1;p<N;p++)if(can[p]==p&&valid(p)){
  ++charts;E P;for(U a:phi)P.ins(a&p);array<U,14>B{};
  if(!force(P,B))continue;++formal;++H[13-P.r];
  cout<<"REL "<<p<<" dim "<<13-P.r<<" B";for(U j=1;j<=13;j++)cout<<' '<<B[j];cout<<'\n';
 }
 cout<<"SUMMARY charts "<<charts<<" formal "<<formal;for(auto [d,n]:H)cout<<" dim "<<d<<' '<<n;cout<<endl;
}
