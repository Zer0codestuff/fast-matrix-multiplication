#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,21>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U> solve(U a)const{U b=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,b};a^=P[j],b^=Q[j];}return {0,b};}
 bool has(U a)const{return !solve(a).first;}
 U rem(U x)const{for(int j=20;j>=0;j--)if(x>>j&1)x^=P[j];return x;}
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
   if(b){if(r!=5||X.r!=3||Y.r!=4)return;}
   else if(r<3||X.r!=3||Y.r<2||!Acanon(A))return;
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
using H0=array<U,3>;
struct XY{U a,b;};
vector<U> sub(const E&X){
 vector<U>V{0};for(U x:X.P)if(x){const U n=V.size();for(U i=0;i<n;i++)V.push_back(V[i]^x);}return V;
}
Atom maybeFactor(U x){
 U a=0,b=0;for(U i=0;i<4;i++)if(U y=x>>(5*i)&31){if(b&&b!=y)return {0,0};b=y;a|=1u<<i;}
 return {a,b};
}
pair<E,E> ax(U x){
 E A,B;array<U,5>Col{};
 for(U i=0;i<4;i++)if(U y=x>>(5*i)&31){
  B.ins(y);for(U j=0;j<5;j++)if(y>>j&1)Col[j]|=1u<<i;
 }
 for(U x:Col)A.ins(x);assert(A.r==B.r);return {A,B};
}
template<class Fn>void pairs(U x,U t,Fn fn){
 auto[A,B]=ax(x);if(A.r>2)return;
 if(A.r==1){
  const auto[a,b]=maybeFactor(x);if(!t||a!=t)return;
  for(U u=1;u<16;u++)if(u!=a&&u<(a^u))fn(dy(u,b),dy(u^a,b),a);
 }else if(A.r==2){
  for(U a:sub(A))if(a)for(U b:sub(B))if(b){
   const U p=dy(a,b),q=p^x;if(p>=q)continue;
   const auto[u,v]=maybeFactor(q);if(!u||u==a||v==b)continue;
   if(!t||(a^u)==t)fn(p,q,a^u);
  }
 }
}
H0 high(U x,U y){
 auto[a,b]=maybeFactor(x);auto[u,v]=maybeFactor(y);assert(a&&u);if(a==u||b==v)return {0,0,0};
 return {dy(a^u,b^v),dy(a,v),dy(u,b)};
}
struct St{
 uint64_t raw=0,direct=0,clean=0,cleanrank=0,small=0,big=0,grid=0,mesh=0,dirty=0,rawnode=0,leaf=0,raw10=0,full=0;
};
struct S{
 St&s;const T&a,&b;E O0,O1,old,A1,B1;vector<U>X,Y;
 vector<H0>H;vector<unsigned>I;E Pl;
 Lbl W;
 S(const T&a,const T&b,St&s):s(s),a(a),b(b){
  E AB;for(U x:a)AB.ins(x);if(AB.r<3)return;
  auto V=atoms(a,b,0,3,O0),T=atoms(a,b,3,4,O1);if(O0.r!=3||O1.r!=4)return;++s.raw;
  for(U j=3;j<7;j++)A1.ins(a[j]),B1.ins(b[j]);assert(B1.r==4);
  old=O0;for(U y:O1.P)old.ins(y);if(old.r!=7)return;++s.direct;
  for(auto[u,v]:V)X.push_back(dy(u,v));for(auto[u,v]:T)Y.push_back(dy(u,v));assert(X.size()==3);
  vector<H0>C;
  for(U x:X)for(U y:Y){auto q=high(x,y);if(q[0]&&!old.has(q[0]))C.push_back(q);}
  if(C.size()<6)return;++s.clean;
  E M=old;for(auto q:C)M.ins(q[1]);if(M.r<13)return;++s.cleanrank;
  for(U v:sub(O0))if(v)pairs(v,0,[&](U x,U q,U t){
   if(old.has(x))return;
   small(x,q,t,C);
  });
 }
 void small(U p,U q,U t,const vector<H0>&C){
  ++s.small;
  // x,y already have A/B factors in their old small support by rank-two expansion.
  E P=old;P.ins(p);assert(P.r==8);
  set<U>Seen;
  for(U v:sub(O1))if(v)pairs(v,t,[&](U y,U z,U){
   if(P.has(y))return;
   if(!Seen.insert(O1.rem(y)).second)return;
   E R=P;R.ins(y);assert(R.r==9);
   E A=A1;auto[w,h]=maybeFactor(y);A.ins(w);if(A.r<3)return;
   // Actual enlarged A pair support must be full even if an old support was only 3D.
   for(U j=0;j<3;j++)A.ins(a[j]);if(A.r<4)return;
   ++s.big;
   auto[w0,h0]=maybeFactor(z);assert(w0==(w^t));
   vector<U>Y0,Y1;
   for(U u:sub(O1)){
    U v=y^u;auto[c,d]=maybeFactor(v);if(!c)continue;
    if(c!=w&&c!=w0)return; // true dirty A affine dimension is exactly one
    (c==w?Y0:Y1).push_back(v);
   }
   if(Y0.empty()||Y1.empty())return;
   array<vector<H0>,4>D;
   for(U r=0;r<4;r++)for(U v:(r&1)?Y1:Y0){
    auto h=high(r&2?q:p,v);if(h[0]&&!R.has(h[0]))D[r].push_back(h);
   }
   for(auto &d:D)if(d.empty())return;++s.grid;
   H.clear();for(auto h:C)if(!R.has(h[0]))H.push_back(h);if(H.size()<6)return;++s.mesh;
   Pl=R;
   dirty(D,0,R,Lbl{},E{});
  });
 }
 bool add(E&Z,Lbl&F,U v,U f){
  if(!F.add(v,f)||F.r>5)return false;Z.ins(v);return Z.r==9+F.r;
 }
 void dirty(const array<vector<H0>,4>&D,U j,const E&K,const Lbl&F,const E&G){
  if(j==4){
   ++s.dirty;E P=old,L=F.ker();for(U y:L.P)P.ins(y);int m=P.r;
   for(U y:G.P)P.ins(y);if(P.r<m+4)return;
   W=F;I.clear();clean(0,K,F,G);return;
  }
  for(auto h:D[j]){
   E R=K,P=G;Lbl J=F;if(!add(R,J,h[0],1))continue;
   P.ins(h[1]|(1u<<20));if(P.r!=int(j+1))continue;
   dirty(D,j+1,R,J,P);
  }
 }
 void clean(U i,const E&K,const Lbl&F,const E&D){
  ++s.rawnode;E P=old;
  E L=F.ker();for(U x:L.P)P.ins(x);
  const int m=P.r;for(U x:D.P)P.ins(x);if(P.r<m+4)return;
  for(U j:I)P.ins(H[j][1]);if(P.r<m+4+int(I.size()))return;
  const U need=6-I.size();
  if(!need){
   ++s.leaf;
   E Z=K;for(U y:I)Z.ins(H[y][1]); // dirty physical diagonals can only help this relaxed geometry
   for(U u:D.P)if(u)Z.ins(u&((1u<<20)-1));
   if(Z.r<K.r+6)return;
   ++s.raw10;
   if(F.r==5){
    E R;for(U a=1;a<16;a++)for(U b=1;b<32;b++){
     U x=dy(a,b);auto[z,f]=F.solve(x);if(!z&&!f)R.ins(x);
    }
    if(R.r==4)++s.full;
   }
   if(s.raw10<=20){
    cout<<"RAW10 unknown "<<F.r<<" A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
    cout<<" LABELS";for(U j=0;j<20;j++)if(F.P[j])cout<<' '<<F.P[j]<<','<<F.F[j];
    cout<<" CLEAN";for(U j:I)cout<<' '<<H[j][0]<<','<<H[j][1];
    cout<<" DIRTY";for(U x:D.P)if(x)cout<<' '<<x;cout<<endl;
   }
   return;
  }
  if(H.size()-i<need)return;
  E Q=P;for(U j=i;j<H.size();j++)Q.ins(H[j][1]);if(Q.r<m+10)return;
  for(U j=i;j+need<=H.size();j++){
   E P=K;Lbl Q=F;if(!add(P,Q,H[j][0],0))continue;
   I.push_back(j);clean(j+1,P,Q,D);I.pop_back();
  }
 }
};
int main(int argc,char**argv){
 auto A=lists(4,false),B=lists(5,true);St s;U k=0,lo=1,hi=1000000;if(argc>2)lo=stoi(argv[1]),hi=stoi(argv[2]);
 cerr<<"types A "<<A.size()<<" B "<<B.size()<<endl;
 for(auto a:A){
  if(++k<lo||k>hi)continue;
  for(auto b:B)S V(a,b,s);
  if(k%2==0)cerr<<"progress "<<k<<" direct "<<s.direct<<" cleanrank "<<s.cleanrank<<" grid "<<s.grid<<" dirty "<<s.dirty<<" nodes "<<s.rawnode<<" raw10 "<<s.raw10<<endl;
 }
 cout<<"SUMMARY range "<<lo<<' '<<hi<<" types "<<A.size()<<' '<<B.size()<<" raw "<<s.raw<<" direct "<<s.direct<<" clean "<<s.clean<<" cleanrank "<<s.cleanrank<<" small "<<s.small<<" big "<<s.big<<" grid "<<s.grid<<" mesh "<<s.mesh<<" dirty "<<s.dirty<<" rawnode "<<s.rawnode<<" leaf "<<s.leaf<<" raw10 "<<s.raw10<<" full "<<s.full<<endl;
}
