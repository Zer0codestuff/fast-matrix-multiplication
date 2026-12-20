#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <optional>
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
struct St{uint64_t raw=0,direct=0,men=0,node=0,leaves=0,pass=0,charts=0;array<uint64_t,8>hist{},numP{};array<uint64_t,3>forms{},preflags{},allflags{},raw8{},full{};};
struct S{
 St&s;const T&a,&b;E old;vector<array<U,5>>H;vector<unsigned>I;int kcap=7;array<E,64>rest{};std::optional<array<Pal,2>>P0;
 S(const T&a,const T&b,St&s):s(s),a(a),b(b){
  if(a[0]==a[1]||a[0]==a[2]||a[1]==a[2])return; // exact D620 entire baseline, all relaxed survivors matched
  E U0,V0;for(U x:a)U0.ins(x);for(U x:b)V0.ins(x);
  if(U0.r<4||V0.r<4)return;if(V0.r==4)kcap=3;
  E P,Q;auto X=atoms(a,b,0,3,P),Y=atoms(a,b,3,4,Q);if(P.r!=3||Q.r!=4)return;++s.raw;
  old=P;for(U y:Q.P)old.ins(y);if(old.r!=7)return;++s.direct;
  for(U i=0;i<X.size();i++)for(U j=0;j<Y.size();j++){
   auto[u,v]=X[i];auto[w,z]=Y[j];if(u==w||v==z)continue;
   const auto g=dy(u^w,v^z);if(old.has(g))continue;
   H.push_back({g,dy(u,z),dy(w,v),i,j});
  }
  if(H.size()<8)return;++s.men;
  for(int j=int(H.size())-1;j>=0;j--){rest[j]=rest[j+1];rest[j].ins(H[j][1]);}
  E D=old;for(auto g:H)D.ins(g[1]);if(D.r<13)return;
  auto n=s.pass;dfs(0,E{},old);
  if(s.pass>n){++s.charts;++s.numP[X.size()];}
 }
 bool add(E&Z,Lbl&F,U v,U f){
  if(!F.add(v,f)||F.r>7)return false;Z.ins(v);return Z.r==7+F.r;
 }
 void validate(U c,const E&base,const Lbl&F,U t,U u){
  ++s.allflags[c];E S=base,L=F.ker();
  assert(L.r==F.r-(c==2?2:1));
  for(U y:L.P)S.ins(y);S.ins(t);S.ins(u);
  E Q=S;
  for(U j:I){
   if(c==2)Q.ins(H[j][1]);
   else{
    auto[a,b]=factor(H[j][0]);
    const U next=c==0?H[j][4]:H[j][3];
    // The known smaller single wrong's A factor is recovered from the
    // selected geometry, and the unknown R wrong supplies its B factor.
    const auto x1=H[j][1],x2=H[j][2];
    auto[v,w]=factor(c==0?x2:x1);
    Q.ins(dy(v,b));
   }
  }
  cout<<"BOTH common "<<c<<" A";for(U x:a)cout<<' '<<x;cout<<" B";for(U x:b)cout<<' '<<x;
  cout<<" TRACE "<<t<<' '<<u<<" HIGH";for(U y:I)cout<<' '<<H[y][3]<<','<<H[y][4];
  cout<<" DIAG";for(U y:I){if(c==2)cout<<' '<<H[y][1];else{auto[a,b]=factor(H[y][0]);auto[v,w]=factor(c==0?H[y][2]:H[y][1]);cout<<' '<<dy(v,b);}}
  cout<<" KNOWN";for(U j=0;j<20;j++)if(F.P[j])cout<<' '<<F.P[j]<<','<<F.F[j];
  cout<<" LOW";for(U y:base.P)if(y)cout<<' '<<y;cout<<" RANKS "<<F.r<<' '<<S.r<<' '<<Q.r<<'\n';
  if(Q.r<S.r+8)return;
  ++s.raw8[c];
  if(s.raw8[c]<=32){
   cout<<"RAW8 common "<<c<<" rank_unknown "<<F.r<<" traces "<<t<<' '<<u<<" A";
   for(U x:a)cout<<' '<<x;cout<<" B";for(U x:b)cout<<' '<<x;
   cout<<" HIGH";for(U y:I)cout<<' '<<H[y][3]<<','<<H[y][4];
   cout<<" KNOWN";for(U j=0;j<20;j++)if(F.P[j])cout<<' '<<F.P[j]<<','<<F.F[j];
   cout<<" low";for(U y:base.P)if(y)cout<<' '<<y;cout<<endl;
  }
  if(F.r!=7)return;
  E K;for(U a=1;a<16;a++)for(U b=1;b<32;b++){
   U x=dy(a,b);auto[z,f]=F.solve(x);if(!z&&!f)K.ins(x);
  }
  if(K.r==L.r)++s.full[c];
 }
 template<class Fn>void pairs(const E&Z,const Lbl&F,const array<vector<Edge>,2>&R,U l,Fn fn){
  if(F.r==7){
   U t=0;bool found=false,B=false;
   for(auto p:R[0]){auto[z,f]=F.solve(p.unknown);if(!z&&f==l){t=p.trace;found=true;break;}}
   if(!found)return;
   for(auto p:R[1]){auto[z,f]=F.solve(p.unknown);if(!z&&f==l){B=true;break;}}
   if(B)fn(Z,F,t);return;
  }
  for(auto p:R[0]){
   E R0=Z;Lbl G=F;if(!add(R0,G,p.unknown,l))continue;
   if(G.r==7){
    for(auto q:R[1]){auto[z,f]=G.solve(q.unknown);if(!z&&f==l){fn(R0,G,p.trace);break;}}
   }else for(auto q:R[1]){
    E R1=R0;Lbl J=G;if(add(R1,J,q.unknown,l))fn(R1,J,p.trace);
   }
  }
 }
 void raw(){
  if(!P0)P0.emplace(array<Pal,2>{Pal(a,b,0,3),Pal(a,b,3,4)});const auto&P=*P0;
  for(auto&x:P[0].M[1])for(auto&y:P[1].M[1]){
   E Z=old,O=x.low;Lbl F;bool ok=true;for(U b:y.low.P)O.ins(b);
   for(U j:I)if(!add(Z,F,H[j][0],x.f[H[j][3]]|(y.f[H[j][4]]<<1))){ok=false;break;}
   if(!ok)continue;++s.forms[2];
   const auto R=link(P[0].X,x,1),T=link(P[1].X,y,1);
   pairs(Z,F,R,1,[&](const E&G,const Lbl&J,U t){
    ++s.preflags[2];
    pairs(G,J,T,2,[&](const E&,const Lbl&K,U u){validate(2,O,K,t,u);});
   });
  }
  for(U c=0;c<2;c++)for(auto&x:P[c].M[2])for(auto&y:P[1-c].M[1]){
   const U t=knownlink(P[c],x,1,P[1-c],y,1);if(!t)continue;
   E Z=old,O=x.low;Lbl F;bool ok=true;for(U b:y.low.P)O.ins(b);
   for(U j:I){
    const U h=x.f[H[j][3+c]],k=y.f[H[j][4-c]];
    if((h&1)!=k||!add(Z,F,H[j][0],h>>1)){ok=false;break;}
   }
   if(!ok)continue;++s.forms[c];++s.preflags[c];
   const auto R=link(P[c].X,x,2);
   pairs(Z,F,R,1,[&](const E&,const Lbl&K,U u){validate(c,O,K,t,u);});
  }
 }
 void dfs(U i,const E&K,const E&L){
  ++s.node;
  if(I.size()==8){
   ++s.leaves;if(K.r<3)return;E Q=L;for(U j:I)Q.ins(H[j][1]);if(Q.r<L.r+6)return;
   ++s.pass;++s.hist[K.r];raw();
   if(s.pass<=16){
    cout<<"PASS A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
    cout<<" rankP2 "<<K.r<<" diag "<<Q.r-L.r<<" chosen";
    for(auto j:I)cout<<' '<<H[j][0]<<','<<H[j][1]<<','<<H[j][2];cout<<endl;
   }
   return;
  }
  if(H.size()-i<8-I.size())return;
  E Q=L;for(U j:I)Q.ins(H[j][1]);for(U y:rest[i].P)Q.ins(y);if(Q.r<L.r+6)return;
  for(U j=i;j+8-I.size()<=H.size();j++){
   E P=K,R=L;P.ins(H[j][0]);R.ins(H[j][0]);if(P.r>kcap||R.r!=7+P.r)continue;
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
 for(auto x:s.hist)cout<<' '<<x;cout<<" literal_catalogue_first";for(auto x:s.numP)cout<<' '<<x;
 for(U c=0;c<3;c++)cout<<" common"<<c<<" forms "<<s.forms[c]<<" one "<<s.preflags[c]<<" two "<<s.allflags[c]<<" raw8 "<<s.raw8[c]<<" allfixed "<<s.full[c];
 cout<<endl;
}
