#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,20>P{};int r=0;
 void ins(U x){while(x){int j=31-__builtin_clz(x);if(P[j])x^=P[j];else{P[j]=x;++r;return;}}}
 U rem(U x)const{for(int j=19;j>=0;j--)if(x>>j&1)x^=P[j];return x;}
};
U pm(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
struct Stats{uint64_t charts=0,steps=0,rels=0,full=0,rank=0,soft=0,catalog=0,eval=0;map<int,uint64_t>H;};
struct Q{
 int d,m,opt;bool good=true;array<U,16>B{};array<vector<U>,15>Columns;Stats&S;
 Q(int d,int m,U b[16],int opt,Stats&S):d(d),m(m),opt(opt),S(S){
  E P;vector<U>X;for(int j=1;j<=m;j++)P.ins(b[j]);assert(P.r==d);
  U z=0;for(int j=0;j<20;j++)if(P.P[j])X.push_back(j);assert(X.size()==size_t(d));
  for(int j=1;j<=m;j++){U a=b[j];for(int i=d-1;i>=0;i--)if(a>>X[i]&1)a^=P.P[X[i]],B[j]|=1u<<i;assert(!a);}
  array<uint64_t,64>R{};int rank=0;
  for(U j=1;j<=U(m);j++){
   uint64_t x=0;for(U i=0;i<4;i++)if(j>>i&1)x^=uint64_t(B[j])<<(d*i);
   while(x){U p=63-__builtin_clzll(x);if(R[p])x^=R[p];else{R[p]=x;++rank;break;}}
  }
  assert(rank<=12);good=rank==12;
  for(U a=1;a<16;a++){
   E P;for(U j=1;j<=U(m);j++)if(__builtin_parity(a&j))P.ins(B[j]);
   for(U x:P.P)if(x)Columns[a-1].push_back(x);
  }
  sort(Columns.begin(),Columns.end(),[](auto&a,auto&b){return a.size()<b.size();});
 }
 bool guard(const E&N,int next){
  for(const auto&A:Columns){E P;for(U x:A)P.ins(N.rem(x));if(P.r<5)return false;}
  array<U,16>C{};for(int j=1;j<=m;j++){C[j]=N.rem(B[j]);if(!C[j])return false;}
  for(int j=1;j<=m;j++)for(int k=j+1;k<=m;k++)if(C[j]==C[k]&&B[j]!=B[k])return false;
  return true;
 }
 void finish(const E&N,U add){
  ++S.full;
  E L;array<U,16>C{};
  for(int j=1;j<=m;j++){
   U r=N.rem(B[j]);assert(!(r&add));U b=0;
   for(U z=((1u<<d)-1)^add,i=0;z;z&=z-1,i++)b|=((r>>__builtin_ctz(z))&1)<<i;
   assert(b&&b<32);C[j]=b;L.ins(pm(j,b));
  }
  if(L.r!=12)return;++S.rank;
  array<E,16>D;for(int j=1;j<=m;j++)for(U b:{1u,2u,4u,8u,16u})D[j].ins(L.rem(pm(j,b)));
  E H;
  for(int j=1;j<=m;j++)for(U a=1;a<16;a++){
   U x=L.rem(pm(a,C[j]));if(x&&!D[j].rem(x))H.ins(x);
  }
  ++S.H[H.r];if(H.r!=8)return;++S.soft;
  for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(b!=C[a]&&!L.rem(pm(a,b)))return;
  ++S.catalog;
  for(U a=1;a<32;a++){E P;for(U j=1;j<=U(m);j++)if(__builtin_parity(a&C[j]))P.ins(j);if(P.r!=4)return;}
  ++S.eval;cout<<"SOFT8 unique "<<m<<" chart "<<opt<<" ATOMS";for(int j=1;j<=m;j++)cout<<' '<<j<<','<<C[j];cout<<'\n';
 }
 void dfs(E N,U rem,U all){
  ++S.steps;if(!guard(N,rem?32-__builtin_clz(rem):0))return;++S.rels;
  if(!rem){finish(N,all);return;}
  const U p=31-__builtin_clz(rem),base=(1u<<p), menu=(base-1)&~all;
  rem^=base;
  for(U v=menu;;v=(v-1)&menu){E T=N;T.ins(base|v);dfs(T,rem,all);if(!v)break;}
 }
 void run(){if(!good)return;for(U p=0;p<(1u<<d);p++)if(__builtin_popcount(p)==d-5)dfs(E{},p,p);}
};
int main(int argc,char**argv){
 int lim=argc>1?stoi(argv[1]):10,m=argc>2?stoi(argv[2]):14;
 int lo=argc>3?stoi(argv[3]):0,hi=argc>4?stoi(argv[4]):99999999,minD=argc>5?stoi(argv[5]):0;
 string line;Stats S;int idx=0;
 while(getline(cin,line))if(line.starts_with("REL ")){
  string text=line.substr(line.find(" dim ")+5);istringstream I(text);int d;string mark;U b[16]{};I>>d>>mark;
  for(int i=1;i<=m;i++)I>>b[i];assert(I&&mark=="B");
  ++idx;if(d>lim||d<minD||idx<lo||idx>hi)continue;
  ++S.charts;Q(d,m,b,idx,S).run();
  if(S.charts%4==0)cout<<"progress "<<idx<<" charts "<<S.charts<<" steps "<<S.steps<<" guard "<<S.rels<<" full "<<S.full<<" rank12 "<<S.rank<<" soft8 "<<S.soft<<" cat "<<S.catalog<<" eval "<<S.eval<<endl;
 }
 cout<<"SUMMARY input "<<idx<<" charts "<<S.charts<<" steps "<<S.steps<<" guard "<<S.rels<<" full "<<S.full<<" rank12 "<<S.rank<<" soft8 "<<S.soft<<" cat "<<S.catalog<<" eval "<<S.eval;
 for(auto [r,n]:S.H)cout<<" rank "<<r<<' '<<n;cout<<endl;
}
