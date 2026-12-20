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
   }else if((A[0]==A[1]&&A[1]==A[2])||(A[3]==A[4]&&A[4]==A[5]))return;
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
struct St{uint64_t raw=0,direct=0,men=0,node=0,leaves=0,pass=0,charts=0;array<uint64_t,3>types{},yp{};array<uint64_t,9>hist{};
 uint64_t codes=0,fir=0,sec=0,rank8=0,full8=0,qualified=0;
 array<uint64_t,9>left{};};
struct Lbl{
  array<U,20>P{},F{};int r=0;
  bool add(U a,U v){
   while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],v^=F[j];else{P[j]=a;F[j]=v;++r;return true;}}
   return !v;
  }
  pair<U,U>solve(U a)const{U f=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,f};a^=P[j];f^=F[j];}return {0,f};}
  E ker()const{
   E M;
   vector<pair<U,U>>X;for(U j=0;j<20;j++)if(P[j])X.push_back({P[j],F[j]});
   U i=0;
   for(U j=0;j<2;j++){
    U p=i;while(p<X.size()&&!(X[p].second>>j&1))++p;
    if(p==X.size())continue;swap(X[i],X[p]);
    for(U q=i+1;q<X.size();q++)if(X[q].second>>j&1)X[q].first^=X[i].first,X[q].second^=X[i].second;
    ++i;
   }
   for(U j=i;j<X.size();j++)assert(!X[j].second),M.ins(X[j].first);
   assert(M.r==r-int(i));return M;
  }
};
struct S{
 int f;St&s;const T&a,&b;E old;vector<array<U,5>>H;vector<unsigned>I;
 S(const T&a,const T&b,St&s):s(s),a(a),b(b){
  auto X=atoms(a,b,0),Y=atoms(a,b,3);f=(X.size()==4)+(Y.size()==4);
  ++s.raw;++s.types[f];for(auto[u,v]:X)old.ins(dy(u,v));for(auto[u,v]:Y)old.ins(dy(u,v));if(old.r!=6)return;++s.direct;
  // Both repeated: line×line contributes ≤2 diagonals, other three combinations ≤1 each.
  if(f==2)return;
  for(U i=0;i<X.size();i++)for(U j=0;j<Y.size();j++){
   auto[u,v]=X[i];auto[w,z]=Y[j];if(u==w||v==z)continue;
   const auto g=dy(u^w,v^z);if(old.has(g))continue;
   H.push_back({g,dy(u,z),dy(w,v),i,j});
  }
  if(H.size()<8)return;++s.men;
  E D=old;for(auto g:H)D.ins(g[1]);if(D.r<12)return;
  auto n=s.pass;dfs(0,E{},old);
  if(s.pass>n){++s.charts;++s.yp[f];}
 }
 bool add(E&Z,Lbl&F,U v,U f){
  const int d=F.r;if(!F.add(v,f)||F.r>8)return false;
  Z.ins(v);return Z.r==6+F.r;
 }
 void raw(){
  for(U i=0;i<3;i++)for(U j=0;j<3;j++){
   E Z=old,O;Lbl F;
   for(U q=0;q<3;q++){
    if(q!=i)O.ins(dy(a[q],b[q]));
    if(q!=j)O.ins(dy(a[3+q],b[3+q]));
   }
   assert(O.r==4);bool ok=true;
   for(U q:I)if(!add(Z,F,H[q][0],(H[q][3]==i)|((H[q][4]==j)<<1))){ok=false;break;}
   if(!ok)continue;++s.codes;
   const U p=dy(a[i],b[i]),q=dy(a[3+j],b[3+j]);
   for(U u=1;u<32;u++)if(u!=b[i]){
    const U xp=dy(a[i],u);
    E A=Z;Lbl G=F;if(!add(A,G,xp,1))continue;
    for(U v=1;v<16;v++)if(v!=a[i]){
     E C=A;Lbl J=G;if(!add(C,J,dy(v,b[i]),1))continue;
     ++s.fir;
     for(U m=1;m<32;m++)if(m!=b[3+j]){
      const U xq=dy(a[3+j],m);E D=C;Lbl K=J;if(!add(D,K,xq,2))continue;
      for(U n=1;n<16;n++)if(n!=a[3+j]){
       E E0=D;Lbl L=K;if(!add(E0,L,dy(n,b[3+j]),2))continue;
       ++s.sec;
       E S=O,L0=L.ker();
       assert(L0.r==L.r-2);
       for(U y:L0.P)S.ins(y);
       S.ins(p^xp);S.ins(q^xq);assert(S.r==L.r+4);
       E R=S;for(U y:I)R.ins(H[y][1]);
       cout<<"BOTH i "<<i<<" j "<<j<<" A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
       cout<<" FOUR "<<xp<<' '<<dy(v,b[i])<<' '<<xq<<' '<<dy(n,b[3+j]);
       cout<<" HIGH";for(U e:I)cout<<' '<<H[e][3]<<','<<H[e][4];
       cout<<" ranks "<<L.r<<' '<<S.r<<' '<<R.r<<'\n';
       if(R.r<S.r+8)continue;
       ++s.rank8;++s.left[L.r];
       if(L.r==8){
        ++s.full8;E Z;for(U aa=1;aa<16;aa++)for(U bb=1;bb<32;bb++){
         U x=dy(aa,bb);auto[z,f]=L.solve(x);if(!z&&!f)Z.ins(x);
        }
        if(Z.r!=6)continue;
        ++s.qualified;cout<<"RAW_FULL_CANDIDATE "<<s.pass<<" roots "<<i<<' '<<j<<" high product archive needed"<<endl;
       }
      }
     }
    }
   }
  }
 }
 void dfs(U i,const E&K,const E&L){
  ++s.node;
  if(I.size()==8){
   ++s.leaves;E Q=L;for(U j:I)Q.ins(H[j][1]);if(Q.r<L.r+6)return;
   ++s.pass;++s.hist[K.r];assert(f==0);raw();
   if(s.pass<=16){
    cout<<"PASS type "<<f<<" A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
    cout<<" rankP2 "<<K.r<<" diag "<<Q.r-L.r<<" chosen";
    for(auto j:I)cout<<' '<<H[j][0]<<','<<H[j][1]<<','<<H[j][2];cout<<endl;
   }
   return;
  }
  if(H.size()-i<8-I.size())return;
  E Q=L;for(U j:I)Q.ins(H[j][1]);for(U j=i;j<H.size();j++)Q.ins(H[j][1]);if(Q.r<L.r+6)return;
  for(U j=i;j+8-I.size()<=H.size();j++){
   E P=K,R=L;P.ins(H[j][0]);R.ins(H[j][0]);if(R.r!=6+P.r)continue;
   I.push_back(j);dfs(j+1,P,R);I.pop_back();
  }
 }
};
int main(){
 auto A=lists(4,false),B=lists(5,true);St s;
 for(auto a:A)for(auto b:B)S V(a,b,s);
 cout<<"SUMMARY A "<<A.size()<<" B "<<B.size()<<" raw "<<s.raw<<" direct "<<s.direct<<" menu "<<s.men<<" nodes "<<s.node<<" leaves "<<s.leaves<<" pass "<<s.pass<<" charts "<<s.charts<<" type";
 for(auto x:s.types)cout<<' '<<x;cout<<" type_yes";for(auto x:s.yp)cout<<' '<<x;cout<<" P2ranks";for(auto x:s.hist)cout<<' '<<x;
 cout<<" codes "<<s.codes<<" firstflags "<<s.fir<<" bothflags "<<s.sec<<" raw8 "<<s.rank8<<" raw8_full "<<s.full8<<" qualify "<<s.qualified<<" leftover_ranks";for(auto x:s.left)cout<<' '<<x;cout<<endl;
}
