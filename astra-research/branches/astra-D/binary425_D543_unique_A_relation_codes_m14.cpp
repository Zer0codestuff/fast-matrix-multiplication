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
const U N=1u<<14;
array<U,4> phi{0,0,0,0};
vector<vector<uint16_t>> G;
vector<U>can(N,0);
bool valid(U p){
 const int w=__builtin_popcount(p);if(w<3||w==4||w==5)return false;
 E A;U x=0;for(U u=p;u;u&=u-1){U a=__builtin_ctz(u)+1;A.ins(a);x^=a;}
 if(w==3)return A.r==2&&!x;
 if(w==6&&A.r==4){
  for(U u=p;u;u&=u-1){U a=__builtin_ctz(u)+1;for(U y=u&(u-1);y;y&=y-1){U b=__builtin_ctz(y)+1;U c=a^b;
   if(c<15&&(p>>(c-1)&1)){U t=p^(1u<<(a-1))^(1u<<(b-1))^(1u<<(c-1));U s=0;for(;t;t&=t-1)s^=__builtin_ctz(t)+1;if(!s)return true;}
  }}return false;
 }
 return true;
}
void setup(){
 for(U a=1;a<15;a++)for(int j=0;j<4;j++)if(a>>j&1)phi[j]|=1u<<(a-1);
 can.assign(N,N);
 for(U a=1;a<16;a++)for(U b=1;b<16;b++)if(a!=b)for(U c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b)){
  U d=15^a^b^c;E R;R.ins(a);R.ins(b);R.ins(c);R.ins(d);if(R.r!=4)continue;
  array<U,14>F{};for(U x=1;x<15;x++){
   U y=(x&1?a:0)^(x&2?b:0)^(x&4?c:0)^(x&8?d:0);assert(y&&y!=15);F[x-1]=1u<<(y-1);
  }
  vector<uint16_t>T(N);for(U x=1;x<N;x++){T[x]=T[x&(x-1)]^F[__builtin_ctz(x)];can[x]=min(can[x],U(T[x]));}
  G.push_back(move(T));
 }assert(G.size()==1344);
}
void solve(U p,U q,map<int,uint64_t>&H,uint64_t&pre,uint64_t&survive){
 ++pre;
 if(__builtin_popcount(p)==6||__builtin_popcount(q)==6||__builtin_popcount(p^q)==6){
  const array<U,3>F{p,q,p^q};for(U z:F)if(__builtin_popcount(z)==6){
   E R;for(U u=z;u;u&=u-1)R.ins(__builtin_ctz(u)+1);
   if(R.r==4){bool ok=false;for(U y:F)if(__builtin_popcount(y)==3&&!(y&~z))ok=true;if(!ok)return;}
  }
 }
 E L;for(U f:phi){L.ins(f&p);L.ins(f&q);}
 array<U,15>B{};
 while(true){
  if(L.r>9)return;
  for(int j=1;j<15;j++){B[j]=L.rem(1u<<(j-1));if(!B[j])return;}
  bool change=false;
  for(U u=1;u<15&&!change;u++)for(U v=u+1;v<15;v++)if(B[u]==B[v]){
   if((u^v)==15)return;
   U z=B[u]^B[u^v];if(z){L.ins(z);change=true;break;}
  }
  if(!change)break;
 }
 for(U a=1;a<16;a++){E P;for(U j=1;j<15;j++)if(__builtin_parity(a&j))P.ins(B[j]);if(P.r<5)return;}
 ++survive;++H[14-L.r];
 cout<<"REL "<<p<<' '<<q<<" dim "<<14-L.r<<" B";for(U j=1;j<15;j++)cout<<' '<<B[j];cout<<'\n';
}
int main(){
 setup();vector<bool>V(N);for(U u=1;u<N;u++)V[u]=valid(u);
 uint64_t pre=0,survive=0;map<int,uint64_t>H;
 for(U p=1;p<N;p++)if(can[p]==p&&V[p]){
  vector<const vector<uint16_t>*>St;for(const auto&T:G)if(T[p]==p)St.push_back(&T);
  for(U q=p+1;q<N;q++)if(q<(p^q)&&V[q]&&V[p^q]&&can[q]>=p&&can[p^q]>=p){
   bool ok=true;for(const auto*T:St)if(min(U((*T)[q]),U((*T)[p^q]))<q){ok=false;break;}if(!ok)continue;
   solve(p,q,H,pre,survive);
  }
 }
 cout<<"SUMMARY pre "<<pre<<" survive "<<survive;for(auto [d,n]:H)cout<<" dim "<<d<<' '<<n;cout<<endl;
}
