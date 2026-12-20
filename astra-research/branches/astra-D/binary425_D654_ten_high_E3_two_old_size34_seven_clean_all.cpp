#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,20>P{},Q{};int r=0;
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
   if(b){if(r!=5||X.r!=3||Y.r<3)return;}
   else if(r!=4||X.r<2||Y.r<3||!Acanon(A))return;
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
struct St{uint64_t raw=0,direct=0,men=0,node=0,leaves=0,pass=0,charts=0;array<uint64_t,8>hist{},numP{};};
struct S{
 St&s;const T&a,&b;E old;vector<array<U,5>>H;vector<unsigned>I;
 S(const T&a,const T&b,St&s):s(s),a(a),b(b){
  E P,Q;auto X=atoms(a,b,0,3,P),Y=atoms(a,b,3,4,Q);if(P.r!=3||Q.r!=4)return;++s.raw;
  old=P;for(U y:Q.P)old.ins(y);if(old.r!=7)return;++s.direct;
  for(U i=0;i<X.size();i++)for(U j=0;j<Y.size();j++){
   auto[u,v]=X[i];auto[w,z]=Y[j];if(u==w||v==z)continue;
   const auto g=dy(u^w,v^z);if(old.has(g))continue;
   H.push_back({g,dy(u,z),dy(w,v),i,j});
  }
  if(H.size()<7)return;++s.men;
  E D=old;for(auto g:H)D.ins(g[1]);if(D.r<14)return;
  auto n=s.pass;dfs(0,E{},old);
  if(s.pass>n){++s.charts;++s.numP[X.size()];}
 }
 void dfs(U i,const E&K,const E&L){
  ++s.node;
  if(I.size()==7){
   ++s.leaves;E Q=L;for(U j:I)Q.ins(H[j][1]);if(Q.r<L.r+7)return;
   ++s.pass;++s.hist[K.r];
   if(s.pass<=10000){
    cout<<"PASS A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
    cout<<" rankP2 "<<K.r<<" diag "<<Q.r-L.r<<" chosen";
    for(auto j:I)cout<<' '<<H[j][0]<<','<<H[j][1]<<','<<H[j][2];cout<<endl;
   }
   return;
  }
  if(H.size()-i<7-I.size())return;
  E Q=L;for(U j:I)Q.ins(H[j][1]);for(U j=i;j<H.size();j++)Q.ins(H[j][1]);if(Q.r<L.r+7)return;
  for(U j=i;j+7-I.size()<=H.size();j++){
   E P=K,R=L;P.ins(H[j][0]);R.ins(H[j][0]);if(P.r>4||R.r!=7+P.r)continue;
   I.push_back(j);dfs(j+1,P,R);I.pop_back();
  }
 }
};
int main(){
 auto A=lists(4,false),B=lists(5,true);St s;U k=0;
 cerr<<"types A "<<A.size()<<" B "<<B.size()<<endl;
 for(auto a:A){
  for(auto b:B)S V(a,b,s);
  if(++k%16==0)cerr<<"progress "<<k<<" direct "<<s.direct<<" menu "<<s.men<<" nodes "<<s.node<<" pass "<<s.pass<<" charts "<<s.charts<<endl;
 }
 cout<<"SUMMARY A "<<A.size()<<" B "<<B.size()<<" raw "<<s.raw<<" direct "<<s.direct<<" menu "<<s.men<<" nodes "<<s.node<<" leaves "<<s.leaves<<" pass "<<s.pass<<" charts "<<s.charts<<" ranks";
 for(auto x:s.hist)cout<<' '<<x;cout<<" literal_catalogue_first";for(auto x:s.numP)cout<<' '<<x;cout<<endl;
}
