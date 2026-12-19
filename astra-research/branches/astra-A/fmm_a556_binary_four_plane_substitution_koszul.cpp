#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <map>
using U=uint32_t;using L=__uint128_t;using Atom=std::array<U,3>;using T=std::vector<Atom>;using Dims=std::array<int,3>;
unsigned pc(U x){return __builtin_popcount(x);}
int high(L x){assert(x); uint64_t hi=uint64_t(x>>64);return hi?127-__builtin_clzll(hi):63-__builtin_clzll(uint64_t(x));}
int rank(const std::vector<L>&V){
 std::array<L,128>B{};int n=0;
 for(L x:V)while(x){int k=high(x);if(B[k])x^=B[k];else{B[k]=x;n++;break;}}
 return n;
}
int binom(int n,int p){int c=1;for(int i=1;i<=p;i++)c=c*(n-i+1)/i;return c;}
struct Wedge{int n=0,m=0;std::array<std::array<int,6>,20>R{};};
std::map<std::pair<int,int>,Wedge> cache;
void init(){
 for(int c=2;c<=6;c++)for(int p=1;p<c-1;p++){
  std::array<int,64>Y{};Y.fill(-1);auto&v=cache[{c,p}];
  for(U x=0;x<(1u<<c);x++)if(pc(x)==unsigned(p+1))Y[x]=v.m++;
  for(U x=0;x<(1u<<c);x++)if(pc(x)==unsigned(p)){
   for(int j=0;j<c;j++)v.R[v.n][j]=(x>>j&1)?-1:Y[x|(1u<<j)];v.n++;
  }
 }
}
int K(const T&T0,const Dims&D,int k,int p){
 auto&F=cache[{D[k],p}];int i=(k+1)%3,j=(k+2)%3;
 if(F.n*D[i]>F.m*D[j])std::swap(i,j);
 assert(F.n*D[i]<=128);
 std::vector<L>M(F.m*D[j],0);
 for(auto t:T0)for(int e=0;e<F.n;e++)for(U v=t[k];v;v&=v-1){
  int w=F.R[e][__builtin_ctz(v)];if(w<0)continue;
  for(U u=t[j];u;u&=u-1)M[w*D[j]+__builtin_ctz(u)]^=L(t[i])<<(e*D[i]);
 }
 return rank(M);
}
int bound(const T&T0,const Dims&D,int goal){
 int b=*std::max_element(D.begin(),D.end());
 for(int p: {2,1,3,4})for(int k: {1,0,2})if(p<D[k]-1){
  int n=K(T0,D,k,p),d=binom(D[k]-1,p);b=std::max(b,(n+d-1)/d);if(b>=goal)return b;
 }
 return b;
}
T cube(std::array<U,4>E){
 std::array<U,9>P{};for(U x:E)while(x){unsigned i=31-__builtin_clz(x);if(P[i])x^=P[i];else{P[i]=x;break;}}
 T V;
 for(int e=0;e<9;e++){U v=1u<<e,w=0;int b=0;
  for(int j=8;j>=0;j--)if((v>>j&1)&&P[j])v^=P[j];
  for(int j=0;j<9;j++)if(!P[j]){w|=(v>>j&1)<<b;b++;}
  assert(b==5);if(w)for(int t=0;t<2;t++)V.push_back({1u<<(2*(e/3)+t),w,1u<<(2*(e%3)+t)});
 }
 return V;
}
T proj(T V,int k,U a,U t){
 assert(pc(a&t)%2);unsigned q=__builtin_ctz(a);U mask=(1u<<q)-1;
 for(auto&v:V){U x=v[k];if(pc(x&a)%2)x^=t;v[k]=(x&mask)|((x>>1)&~mask);}
 V.erase(std::remove_if(V.begin(),V.end(),[&](auto v){return !v[k];}),V.end());return V;
}
bool one(const T&T0,const Dims&D,int goal,int& axis,U& alpha,int& cnt){
 for(int mode=0;mode<3;mode++)for(U a=1;a<(1u<<D[mode]);a++){
  int i=(mode+1)%3,j=(mode+2)%3;std::array<U,6> S{};
  for(auto t:T0)if(pc(a&t[mode])%2)for(U x=t[i];x;x&=x-1)S[__builtin_ctz(x)]^=t[j];
  if(std::none_of(S.begin(),S.end(),[](U x){return bool(x);}))continue;
  bool ok=true;auto dims=D;dims[mode]--;
  for(U t=1;t<(1u<<D[mode]);t++)if(pc(a&t)%2){
   cnt++;if(bound(proj(T0,mode,a,t),dims,goal-1)<goal-1){ok=false;break;}
  }
  if(ok){axis=mode;alpha=a;return true;}
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==2);init();std::ifstream in(argv[1]);std::string key;
 unsigned n,active=0,passed=0,left=0,right=0,x=0;
 for(;in>>key;){
  if(key!="ORBIT")break;in>>n;std::array<U,4>E;for(auto&r:E)in>>r;in>>active>>left>>right;for(int j=0;j<6;j++)in>>x;
  T V=cube(E);Dims D={6,5,6};
  int b=bound(V,D,10),k=-1,ct=0;U a=0;
  if(b<10&&one(V,D,10,k,a,ct))b=10;
  passed+=b>=10;
  std::cout<<"CLASS "<<n;for(auto e:E)std::cout<<" "<<e;std::cout<<" "<<active<<" "<<b<<" "<<k<<" "<<a<<" "<<ct<<"\n";
 }
 std::cout<<"DONE "<<passed<<"\n";
}
