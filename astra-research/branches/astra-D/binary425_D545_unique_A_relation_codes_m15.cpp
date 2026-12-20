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

using W=uint64_t;
const U N=1u<<15;
array<U,4> phi{0,0,0,0};
struct Tr{
 array<uint16_t,128>a{};array<uint16_t,256>b{};
 U run(U x)const{return a[x&127]^b[x>>7];}
};
vector<Tr>G;
vector<U>can(N,0), sr(N,0),V(N,0);
bool valid(U p){
 const int w=__builtin_popcount(p);if(w<3||w==4||w==5)return false;
 E A;U x=0;for(U u=p;u;u&=u-1){U a=__builtin_ctz(u)+1;A.ins(a);x^=a;}
 if(w==3)return A.r==2&&!x;
 if(w==6&&A.r==4){
  sr[p]=1;
  for(U u=p;u;u&=u-1){U a=__builtin_ctz(u)+1;for(U y=u&(u-1);y;y&=y-1){U b=__builtin_ctz(y)+1;U c=a^b;
   if(p>>(c-1)&1){U t=p^(1u<<(a-1))^(1u<<(b-1))^(1u<<(c-1));U s=0;for(;t;t&=t-1)s^=__builtin_ctz(t)+1;if(!s)return true;}
  }}return false;
 }
 return true;
}
void setup(){
 for(U a=1;a<16;a++)for(int j=0;j<4;j++)if(a>>j&1)phi[j]|=1u<<(a-1);
 can.assign(N,N);
 for(U a=1;a<16;a++)for(U b=1;b<16;b++)if(a!=b)for(U c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))for(U d=1;d<16;d++){
  E R;R.ins(a);R.ins(b);R.ins(c);R.ins(d);if(R.r!=4)continue;
  array<U,15>F{};for(U x=1;x<16;x++){
   U y=(x&1?a:0)^(x&2?b:0)^(x&4?c:0)^(x&8?d:0);assert(y);F[x-1]=1u<<(y-1);
  }
  Tr T;for(U x=1;x<128;x++)T.a[x]=T.a[x&(x-1)]^F[__builtin_ctz(x)];
  for(U x=1;x<256;x++)T.b[x]=T.b[x&(x-1)]^F[__builtin_ctz(x)+7];
  G.push_back(T);
 }assert(G.size()==20160);
 for(U j=1;j<N;j++)if(can[j]==N)for(const auto&T:G)can[T.run(j)]=j;
}
bool force(E&L,array<U,16>&B){
 while(true){
  if(L.r>10)return false;
  for(int j=1;j<16;j++){B[j]=L.rem(1u<<(j-1));if(!B[j])return false;}
  bool change=false;
  for(U u=1;u<16&&!change;u++)for(U v=u+1;v<16;v++)if(B[u]==B[v]){
   U z=B[u]^B[u^v];if(z){L.ins(z);change=true;break;}
  }
  if(!change)break;
 }
 for(U a=1;a<16;a++){E P;for(U j=1;j<16;j++)if(__builtin_parity(a&j))P.ins(B[j]);if(P.r<5)return false;}
 return true;
}
vector<vector<U>> K[5];
void spaces(){
 for(U p=0;p<16;p++){
  U k=__builtin_popcount(p);vector<U>M;for(U x=p;x;x&=x-1)M.push_back(__builtin_ctz(x));
  vector<pair<U,U>>T;
  for(U a:M)for(U j=0;j<a;j++)if(!(p>>j&1))T.push_back({a,j});
  for(U s=0;s<(1u<<T.size());s++){
   array<U,4>R{};for(U j:M)R[j]=1u<<j;
   for(U q=s;q;q&=q-1){auto [a,b]=T[__builtin_ctz(q)];R[a]^=1u<<b;}
   vector<U>V;for(U r:R)if(r){U t=0;for(U q=r;q;q&=q-1)t^=phi[__builtin_ctz(q)];V.push_back(t);}
   assert(V.size()==k);K[k].push_back(V);
  }
 }
 assert(K[0].size()==1&&K[1].size()==15&&K[2].size()==35&&K[3].size()==15&&K[4].size()==1);
}
vector<U> ker(const vector<U>&T,const array<U,16>&B,const E&Q){
 array<W,60>P{};array<U,60>R{};E X;vector<U>O;
 for(U j=0;j<15;j++){
  W p=0;for(size_t k=0;k<T.size();k++)if(T[k]>>j&1)p^=W(B[j+1])<<(15*k);
  U z=1u<<j;while(p){U t=63-__builtin_clzll(p);if(P[t])p^=P[t],z^=R[t];else{P[t]=p;R[t]=z;break;}}
  if(!p){z=Q.rem(z);if(z){auto n=X.r;X.ins(z);if(X.r>n)O.push_back(z);}}
 }
 return O;
}
struct St{uint64_t pair=0,pairpass=0,raw=0,passed=0,stabil=0,formal=0;map<int,uint64_t>hp,hf;};
void finish(U p,U q,U r,E L,St&S){
 ++S.passed;array<U,7>F{p,q,p^q,r,p^r,q^r,p^q^r};
 for(U z:F)if(sr[z]){
  bool ok=false;for(U y:F)if(__builtin_popcount(y)==3&&!(y&~z))ok=true;if(!ok)return;
 }
 for(U a:phi)L.ins(r&a);array<U,16>B{};
 if(!force(L,B))return;
 ++S.formal;++S.hf[15-L.r];
 cout<<"REL "<<p<<' '<<q<<' '<<r<<" dim "<<15-L.r<<" B";for(U j=1;j<16;j++)cout<<' '<<B[j];cout<<'\n';
}
int main(int argc,char**argv){
 setup();spaces();for(U u=1;u<N;u++)V[u]=valid(u);St S;
 U lo=argc>1?stoul(argv[1]):0,hi=argc>2?stoul(argv[2]):N;
 for(U p=1;p<N;p++)if(can[p]==p&&V[p]&&p>=lo&&p<=hi){
  vector<const Tr*>St;for(const auto&T:G)if(T.run(p)==p)St.push_back(&T);
  for(U q=p+1;q<N;q++)if(q<(p^q)&&V[q]&&V[p^q]&&can[q]>=p&&can[p^q]>=p){
   bool ok=true;for(const auto*T:St)if(min(T->run(q),T->run(p^q))<q){ok=false;break;}if(!ok)continue;
   ++S.pair;E L,Q;Q.ins(p);Q.ins(q);for(U a:phi){L.ins(p&a);L.ins(q&a);}array<U,16>B{};
   if(!force(L,B))continue;++S.pairpass;++S.hp[15-L.r];
   vector<const Tr*>StQ;for(const auto*T:St)if(T->run(q)==q||T->run(q)==(p^q))StQ.push_back(T);
   array<bool,N>seen{};
   auto test=[&](U r){if(seen[r])return;seen[r]=true;++S.raw;
    U F[4]={r,r^p,r^q,r^p^q};for(U z:F)if(!V[z]||can[z]<p)return;
    for(const auto*T:StQ)if(Q.rem(T->run(r))<r)return;
    ++S.stabil;finish(p,q,r,L,S);
   };
   const int k=max(0,9-(15-L.r));assert(k<=4);
   for(const auto&T:K[k]){
    const auto O=ker(T,B,Q);vector<U>Z{0};for(U v:O){size_t n=Z.size();for(size_t j=0;j<n;j++)Z.push_back(Z[j]^v);}
    for(size_t j=1;j<Z.size();j++)test(Z[j]);
   }
  }
  cout<<"progress "<<p<<" pairs "<<S.pair<<" pairpass "<<S.pairpass<<" raw "<<S.raw<<" canonical "<<S.stabil<<" formal "<<S.formal<<endl;
 }
 cout<<"SUMMARY pairs "<<S.pair<<" pairpass "<<S.pairpass<<" raw "<<S.raw<<" canonical "<<S.stabil<<" formal "<<S.formal;
 for(auto [d,n]:S.hp)cout<<" pairsdim "<<d<<' '<<n;
 for(auto [d,n]:S.hf)cout<<" formaldim "<<d<<' '<<n;
 cout<<endl;
}
