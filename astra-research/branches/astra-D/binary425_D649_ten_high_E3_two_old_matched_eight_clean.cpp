#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,20>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}bool has(U a)const{while(a){int j=31-__builtin_clz(a);if(!P[j])return false;a^=P[j];}return true;}};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using T=array<U,6>;using Atom=array<U,2>;
vector<T>lists(int d,bool b){
 vector<T>R;T A{};
 auto rec=[&](auto&&f,int n,int r)->void{
  if(n==6){
   if(b){
    E X,Y;for(int j=0;j<3;j++)X.ins(A[j]),Y.ins(A[3+j]);if(X.r!=3||Y.r!=3)return;
   }else{E X,Y;for(int j=0;j<3;j++)X.ins(A[j]),Y.ins(A[3+j]);if(X.r!=3||Y.r!=3)return;}
   R.push_back(A);return;
  }
  for(U x=1;x<=(1u<<r);x++){
   if(x==(1u<<r)&&r==d)continue;
   if(b&&n<3&&x!=(1u<<r))continue;
   A[n]=x;f(f,n+1,r+(x==(1u<<r)));
  }
 };rec(rec,0,0);return R;
}
vector<Atom> atoms(const T&A,const T&B,int n){
 vector<Atom>V;
 for(U m=1;m<8;m++){
  U a=A[n+__builtin_ctz(m)],b=0;bool ok=true;
  for(U z=m;z;z&=z-1){U i=n+__builtin_ctz(z);if(A[i]!=a){ok=false;break;}b^=B[i];}
  if(ok)V.push_back({a,b});
 }
 return V;
}
struct St{uint64_t raw=0,direct=0,men=0,node=0,leaves=0,pass=0,charts=0;array<uint64_t,3>types{},yp{};};
struct S{
 int f;St&s;const T&a,&b;E old;vector<array<U,3>>H;vector<unsigned>I;
 S(const T&a,const T&b,St&s):s(s),a(a),b(b){
  auto X=atoms(a,b,0),Y=atoms(a,b,3);f=(X.size()==4)+(Y.size()==4);
  ++s.raw;++s.types[f];for(auto[u,v]:X)old.ins(dy(u,v));for(auto[u,v]:Y)old.ins(dy(u,v));if(old.r!=6)return;++s.direct;
  // Both repeated: line×line contributes ≤2 diagonals, other three combinations ≤1 each.
  if(f==2)return;
  for(auto[u,v]:X)for(auto[w,z]:Y)if(u!=w&&v!=z){
   const auto g=dy(u^w,v^z);if(old.has(g))continue;
   H.push_back({g,dy(u,z),dy(w,v)});
  }
  if(H.size()<8)return;++s.men;
  E D=old;for(auto g:H)D.ins(g[1]);if(D.r<14)return;
  auto n=s.pass;dfs(0,E{},old);
  if(s.pass>n){++s.charts;++s.yp[f];}
 }
 void dfs(U i,const E&K,const E&L){
  ++s.node;
  if(I.size()==8){
   ++s.leaves;E Q=L;for(U j:I)Q.ins(H[j][1]);if(Q.r<L.r+8)return;
   ++s.pass;
   if(s.pass<=16){
    cout<<"PASS type "<<f<<" A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
    cout<<" rankP2 "<<K.r<<" diag "<<Q.r-L.r<<" chosen";
    for(auto j:I)cout<<' '<<H[j][0]<<','<<H[j][1]<<','<<H[j][2];cout<<endl;
   }
   return;
  }
  if(H.size()-i<8-I.size())return;
  E Q=L;for(U j:I)Q.ins(H[j][1]);for(U j=i;j<H.size();j++)Q.ins(H[j][1]);if(Q.r<L.r+8)return;
  for(U j=i;j+8-I.size()<=H.size();j++){
   E P=K,R=L;P.ins(H[j][0]);R.ins(H[j][0]);if(P.r>5||R.r!=6+P.r)continue;
   I.push_back(j);dfs(j+1,P,R);I.pop_back();
  }
 }
};
int main(){
 auto A=lists(4,false),B=lists(5,true);St s;
 for(auto a:A)for(auto b:B)S V(a,b,s);
 cout<<"SUMMARY A "<<A.size()<<" B "<<B.size()<<" raw "<<s.raw<<" direct "<<s.direct<<" menu "<<s.men<<" nodes "<<s.node<<" leaves "<<s.leaves<<" pass "<<s.pass<<" charts "<<s.charts<<" type";
 for(auto x:s.types)cout<<' '<<x;cout<<" type_yes";for(auto x:s.yp)cout<<' '<<x;cout<<endl;
}
