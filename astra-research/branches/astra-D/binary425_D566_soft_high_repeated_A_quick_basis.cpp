#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
#include <fstream>
#include <sstream>
using namespace std;using U=uint32_t;
struct E{
 array<U,20>P{},Q{};int n=0;
 bool ins(U u,U v=0){while(u){int j=31-__builtin_clz(u);if(P[j])u^=P[j],v^=Q[j];else{P[j]=u;Q[j]=v;++n;return true;}}return false;}
 pair<U,U> solve(U u)const{U v=0;for(int j=19;j>=0;j--)if(u>>j&1)u^=P[j],v^=Q[j];return {u,v};}
};
U pm(U a,U b){U z=0;for(int j=0;j<3;j++)if(a>>j&1)z|=b<<(5*j);return z;}
vector<array<U,2>> pairs(){
 vector<array<U,2>>B;
 for(U a=1;a<32;a++)for(U b=a+1;b<32;b++)if((a^b)>b)B.push_back({a,b});
 assert(B.size()==155);return B;
}
vector<array<U,2>> options(U a,U b){
 set<array<U,2>>S;
 for(U x:{0u,a})for(U y:{0u,b})S.insert({x,y});
 for(U x:{0u,a})for(U z:{0u,a^b})S.insert({x,x^z});
 for(U y:{0u,b})for(U z:{0u,a^b})S.insert({y^z,y});
 return {S.begin(),S.end()};
}
struct E8{
 array<U,8>P{};int n=0;
 void ins(U x){while(x){int i=31-__builtin_clz(x);if(P[i])x^=P[i];else{P[i]=x;++n;return;}}}
 bool in(U x)const{while(x){int i=31-__builtin_clz(x);if(!P[i])return false;x^=P[i];}return true;}
};
struct Stats {uint64_t charts=0,Ws=0,trials=0,fiber=0,qcut=0,row=0,col=0,yes=0;array<uint64_t,9>hist{};};
struct Lift{
 array<U,10>u,v,F{};
 array<array<pair<U,U>,32>,8>Q{};
 array<U,32>W{},F0{},F1{},PackB{};
 array<U,32768>PackA{};
 array<U,2>ghost{};
 array<bool,5> anchor{};
 vector<array<U,3>>triple;
 vector<array<U,2>>projectedTags;
 Stats &S; int type;
 Lift(int t,U p,U q,U b,U h,U k,Stats &S):S(S),type(t){
  if(t==0)u={1,2,5,5,6,3,3,4,7,7};else u={3,3,5,7,7,2,2,4,6,6};
  v={1,2,4,8,16,p,q,b,h,k};
  ++S.charts;
  E P,A;
  for(int j=0;j<10;j++)assert(P.ins(pm(u[j],v[j]),1u<<j));
  for(int j=0;j<5;j++)anchor[j]=A.ins(u[j]);
  assert(A.n==3);
  U row=0;vector<int>free;for(int j=0;j<15;j++)if(!P.P[j])free.push_back(j);assert(free.size()==5);
  for(int j:free)row|=1u<<j;
  for(U i=row;;i=(i-1)&row){U p=0;for(size_t j=0;j<5;j++)p|=(i>>free[j]&1)<<j;PackA[i]=p;if(!i)break;}

  for(U a=0;a<8;a++)for(U b=1;b<32;b++){
   Q[a][b]=P.solve(pm(a,b));
   if(a&&!Q[a][b].first)projectedTags.push_back({a,b});
   Q[a][b].first=PackA[Q[a][b].first];
  }
  for(U a=1;a<16;a++)for(U b=a+1;b<16;b++)if(b<(a^b))triple.push_back({a,b,a^b});assert(triple.size()==35);
 }
 U f(U c)const{return F0[c&31]^F1[c>>5];}
 bool quickrow(){
  array<U,3>R{},C{};U s=0;
  auto add=[&](U j,U a,U b,U f)->bool{
   U c=PackB[b];if(f&&f!=W[b])return false;
   if(f)s|=1u<<j;
   for(U x=a;x;x&=x-1)R[__builtin_ctz(x)]|=1u<<j;
   for(U x=c;x;x&=x-1)C[__builtin_ctz(x)]|=1u<<j;
   return true;
  };
  for(U j=0;j<5;j++)assert(add(j,u[j],v[j],F[j]));
  assert(add(7,u[7],v[7],F[7]));
  for(U j:{5u,8u}){
   U n=0;
   for(U m=1;m<=3&&n<2;m++){
    const U b=(m&1?v[j]:0)^(m&2?v[j+1]:0), f=(m&1?F[j]:0)^(m&2?F[j+1]:0);
    if(add(j+n,u[j],b,f))++n;
   }
   assert(n==2);
  }
  array<U,8>T{},V{};T[0]=s;
  for(U j=1;j<8;j++){U k=__builtin_ctz(j),h=j&(j-1);T[j]=T[h]^R[k];V[j]=V[h]^C[k];}
  for(U j=1;j<8;j++)for(U w:T)if(!(w&V[j]))return false;
  return true;
 }
 void finish(){
  ++S.trials;if(!quickrow()){++S.qcut;return;}
  for(U i=1;i<32;i++){const auto k=__builtin_ctz(i);const U j=i&(i-1);F0[i]=F0[j]^F[k];F1[i]=F1[j]^F[k+5];}
  array<U,16>T{};for(U x:{ghost[0],ghost[1],ghost[0]^ghost[1]})T[1]|=1u<<x;
  for(auto [a,b]:projectedTags){
   U x=f(Q[a][b].second);
   if(x==0)T[a<<1]|=1u<<b;
   if(x==W[b])T[(a<<1)|1]|=1u<<b;
  }
  for(U a=1;a<16;a++)if(__builtin_popcount(T[a])>3)return;++S.fiber;
  vector<array<U,2>> A;
  for(U x=1;x<16;x++)for(U u=T[x];u;u&=u-1)A.push_back({x,U(__builtin_ctz(u))});
  // Functionals killing e0 are already tested on the normalized quotient.
  for(U phi=1;phi<16;phi+=2){E R;for(auto [a,b]:A)if(__builtin_parity(phi&a))R.ins(b);if(R.n!=5)return;}++S.row;
  for(U phi=1;phi<32;phi++){E R;for(auto [a,b]:A)if(__builtin_parity(phi&b))R.ins(a);if(R.n!=4)return;}++S.col;
  auto rr=[&](U a,U b){const auto [r,c]=Q[a>>1][b];return (r<<3)|PackB[f(c)^(a&1?W[b]:0)];};
  array<E8,16> R;
  for(U a=1;a<16;a++)for(U b:{1u,2u,4u,8u,16u})R[a].ins(rr(a,b));
  E8 J;
  for(auto [a,b]:A)for(U x=1;x<16;x++){
   U r=rr(x,b);if(r&&R[a].in(r))J.ins(r);
  }
  assert(J.n<=8);++S.hist[J.n];
  if(J.n!=8)return;
  ++S.yes;
  cout<<"SOFT8 type "<<type<<" ghost "<<ghost[0]<<' '<<ghost[1]<<" BASIS";for(int j=0;j<10;j++)cout<<" ("<<u[j]<<','<<v[j]<<','<<F[j]<<')';
  cout<<" ATOMS";for(auto [a,b]:A)cout<<' '<<a<<','<<b;cout<<'\n';

 }
 void active(int k,const vector<array<U,2>>&A,const vector<array<U,2>>&B){
  if(k==5){
   const vector<U>M=W[v[7]]?vector<U>{0u,W[v[7]]}:vector<U>{0u};
   for(auto a:A)for(U m:M)for(auto b:B){
    F[5]=a[0];F[6]=a[1];F[7]=m;F[8]=b[0];F[9]=b[1];finish();
   }
   return;
  }
  F[k]=0;active(k+1,A,B);
  if(!anchor[k]&&W[v[k]]){F[k]=W[v[k]];active(k+1,A,B);}
 }
 void run(const vector<array<U,2>>&P){
  for(const auto w:P){
   ghost=w;E G;G.ins(w[0]);G.ins(w[1]);for(U b=0;b<32;b++)W[b]=G.solve(b).first;
   ++S.Ws;
   vector<int>free;for(int j=0;j<5;j++)if(!G.P[j])free.push_back(j);assert(free.size()==3);
   for(U x=0;x<32;x++){U c=G.solve(x).first,z=0;for(int j=0;j<3;j++)z|=(c>>free[j]&1)<<j;PackB[x]=z;}
   const auto a=options(W[v[5]],W[v[6]]),b=options(W[v[8]],W[v[9]]);active(0,a,b);
  }
 }
};
int main(int argc,char**argv){
 int t=stoi(argv[1]);auto P=pairs();Stats S;string line;
 while(getline(cin,line))if(line.starts_with("PASS ")){
  U a,b,c,d,e;istringstream I(line.substr(5));I>>a>>b>>c>>d>>e;assert(I);Lift(t,a,b,c,d,e,S).run(P);
 }
 cout<<"SUMMARY "<<t<<" projected "<<S.charts<<" W "<<S.Ws<<" exact rankone lifts "<<S.trials<<" fiber "<<S.fiber<<" quickcut "<<S.qcut<<" row "<<S.row<<" col "<<S.col<<" exact positives "<<S.yes;
 for(int i=0;i<9;i++)cout<<" rank "<<i<<' '<<S.hist[i];cout<<endl;
}
