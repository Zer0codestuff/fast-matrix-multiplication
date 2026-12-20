#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,21>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U> solve(U a)const{U b=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,b};a^=P[j],b^=Q[j];}return {0,b};}
 bool has(U a)const{return !solve(a).first;}
};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using T=array<U,7>;using Atom=array<U,2>;
T renorm(const T&A,const T&Order){
 E E0;T r{};
 for(U i=0;i<7;i++){
  U x=A[Order[i]];auto [z,c]=E0.solve(x);if(z){U d=1u<<E0.r;E0.ins(z,c^d);c=d;}
  r[i]=c;
 }
 return r;
}
bool Acanon(const T&A){
 array<U,3>x{0,1,2};
 do{
  array<U,4>y{3,4,5,6};
  do{if(renorm(A,{x[0],x[1],x[2],y[0],y[1],y[2],y[3]})<A)return false;}while(next_permutation(y.begin(),y.end()));
 }while(next_permutation(x.begin(),x.end()));
 return true;
}
vector<T>lists(int d,bool b){
 vector<T>R;T A{};
 auto rec=[&](auto&&f,int n,int r)->void{
  if(n==7){
   E X,Y;for(int j=0;j<3;j++)X.ins(A[j]);for(int j=3;j<7;j++)Y.ins(A[j]);
   if(b){if(X.r!=3||Y.r<3)return;}
   else if(X.r<2||Y.r<2||!Acanon(A))return;
   R.push_back(A);return;
  }
  for(U x=1;x<=(1u<<r);x++){
   if(x==(1u<<r)&&r==d)continue;
   if(b&&n<3&&x!=(1u<<r))continue;
   A[n]=x;f(f,n+1,r+(x==(1u<<r)));
  }
 };rec(rec,0,0);return R;
}
vector<Atom> atoms(const T&A,const T&B,int n,int k,E&P){
 array<U,16>V{};vector<Atom>R;
 for(U i=0;i<U(k);i++)P.ins(dy(A[n+i],B[n+i]));
 for(U m=1;m<(1u<<k);m++){
  U j=__builtin_ctz(m);U x=V[m&(m-1)]^dy(A[n+j],B[n+j]);V[m]=x;
  U a=0,b=0;bool ok=true;
  for(U i=0;i<4;i++)if(U y=x>>(5*i)&31){a|=1u<<i;if(!b)b=y;else if(b!=y)ok=false;}
  if(ok&&a&&b)R.push_back({a,b});
 }
 return R;
}
#include "binary425_D623_size34_raw_checker.inc"
struct St{
 uint64_t raw=0,direct=0,noticed=0,forms=0,menus=0,pre=0,nodes=0,leaves=0,pass=0,clean6=0,charts=0;
 array<uint64_t,8>hist{},rawhist{};array<array<uint64_t,17>,17>pairRanks{};
};
struct S{
 St&s;const T&a,&b;E full;vector<array<U,5>>H;
 vector<array<U,3>>V;vector<U>I;int cap=7;
 S(const T&a,const T&b,St&s):s(s),a(a),b(b){
  E U0,U1,B0;for(U x:a)U0.ins(x);for(U x:b)B0.ins(x);for(U j=3;j<7;j++)U1.ins(a[j]);
  E P;for(U j=0;j<3;j++)P.ins(a[j]);
  if(P.r!=3||U0.r<4||U1.r<3||B0.r<4)return;if(B0.r==4)cap=3;
  E W,Y;auto X=atoms(a,b,0,3,W),Y0=atoms(a,b,3,4,Y);if(W.r!=3||Y.r!=4)return;++s.raw;
  full=W;for(U y:Y.P)full.ins(y);if(full.r!=7)return;++s.direct;
  for(U i=0;i<X.size();i++)for(U j=0;j<Y0.size();j++){
   auto[u,v]=X[i];auto[w,z]=Y0[j];if(u==w||v==z)continue;
   const auto g=dy(u^w,v^z);if(full.has(g))continue;
   H.push_back({g,dy(u,z),dy(w,v),i,j});
  }
  if(H.size()<10)return;++s.noticed;
  const array<Pal,2>P0{Pal(a,b,0,3),Pal(a,b,3,4)};
  auto before=s.pass;
  for(auto F:P0[0].M[1])for(auto G:P0[1].M[1]){
   ++s.forms;E low=F.low;for(U y:G.low.P)low.ins(y);assert(low.r==5);
   V.clear();E raw=low,clean=low;U n=0,t=0;
   for(auto h:H)if(F.f[h[3]]==G.f[h[4]]){
    U r=F.f[h[3]];V.push_back({h[0],h[1],r});raw.ins(h[1]|(r<<20));if(r)++t;else clean.ins(h[1]),++n;
   }
   if(V.size()<10||n<5||!t)continue;++s.menus;
   E R0,C0;
   auto reverse=[](U x){U z=0;for(U i=0;i<21;i++)if(x>>i&1)z|=1u<<(20-i);return z;};
   for(U y:low.P)R0.ins(reverse(y)),C0.ins(reverse(y));
   for(auto q:V){R0.ins(reverse(q[1]|(q[2]<<20)));if(!q[2])C0.ins(reverse(q[1]));}
   assert(raw.r==R0.r&&clean.r==C0.r);++s.pairRanks[raw.r-5][clean.r-5];
   if(raw.r<15||clean.r<10)continue;++s.pre;
   dfs(0,0,E(full),Lbl{},low);
  }
  if(before<s.pass)++s.charts;
 }
 void dfs(U i,U n,const E&K,const Lbl&F,const E&low){
  ++s.nodes;
  U need=10-I.size();
  if(!need){
   if(n<5||n==10||F.r<3)return;++s.leaves;
   E R=low,G=F.ker();for(U y:G.P)R.ins(y);const int m=R.r;
   for(U q:I)R.ins(V[q][1]|(V[q][2]<<20));
   ++s.rawhist[min(7,R.r-m)];
   if(R.r<m+10)return;
   E C=K;for(U q:I)C.ins(V[q][1]);if(C.r<K.r+6)return;
   ++s.pass;++s.hist[F.r];if(s.pass<40){
    cout<<"RAW10 A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
    cout<<" KNOWN";for(U q=0;q<20;q++)if(F.P[q])cout<<' '<<F.P[q]<<','<<F.F[q];
    cout<<" HIGH";for(U q:I)cout<<' '<<V[q][0]<<','<<V[q][1]<<','<<V[q][2];cout<<endl;
   }
   return;
  }
  if(V.size()-i<need)return;
  E Q=low,U0=F.ker();for(U y:U0.P)Q.ins(y);const int m=Q.r;
  for(U j:I)Q.ins(V[j][1]|(V[j][2]<<20));
  for(U j=i;j<V.size();j++)Q.ins(V[j][1]|(V[j][2]<<20));
  if(Q.r<m+10)return;
  for(U j=i;j+need<=V.size();j++){
   E P=K;Lbl Q=F;if(!Q.add(V[j][0],V[j][2])||Q.r>cap)continue;
   P.ins(V[j][0]);if(P.r!=7+Q.r)continue;
   I.push_back(j);dfs(j+1,n+!V[j][2],P,Q,low);I.pop_back();
  }
 }
};
int main(){
 auto A=lists(4,false),B=lists(5,true);St s;U k=0;
 cerr<<"types A "<<A.size()<<" B "<<B.size()<<endl;
 for(auto a:A){
  for(auto b:B)S V(a,b,s);
  if(++k%16==0)cerr<<"progress "<<k<<" direct "<<s.direct<<" high "<<s.noticed<<" signs "<<s.menus<<" pre "<<s.pre<<" nodes "<<s.nodes<<" pass "<<s.pass<<endl;
 }
 cout<<"SUMMARY A "<<A.size()<<" B "<<B.size()<<" raw "<<s.raw<<" direct "<<s.direct<<" high "<<s.noticed<<" forms "<<s.forms<<" menus "<<s.menus<<" pre "<<s.pre<<" nodes "<<s.nodes<<" leaves "<<s.leaves<<" pass "<<s.pass<<" charts "<<s.charts<<" ranks";
 for(auto x:s.hist)cout<<' '<<x;cout<<" rawhist_capped7";for(auto x:s.rawhist)cout<<' '<<x;cout<<endl;
 for(U i=0;i<17;i++)for(U j=0;j<17;j++)if(s.pairRanks[i][j])cout<<"RANKPAIR "<<i<<' '<<j<<' '<<s.pairRanks[i][j]<<endl;
}
