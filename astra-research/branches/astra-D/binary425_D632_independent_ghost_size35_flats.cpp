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
 U rem(U x)const{for(int j=19;j>=0;j--)if(x>>j&1)x^=P[j];return x;}
};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using T=array<U,8>;using Atom=array<U,2>;
T renorm(const T&A,const T&Order){
 E E0;T r{};
 for(U i=0;i<8;i++){
  U x=A[Order[i]];auto [z,c]=E0.solve(x);if(z){U d=1u<<E0.r;E0.ins(z,c^d);c=d;}
  r[i]=c;
 }
 return r;
}
bool Acanon(const T&A){
 array<U,3>x{0,1,2};
 do{
  array<U,5>y{3,4,5,6,7};
  do{if(renorm(A,{x[0],x[1],x[2],y[0],y[1],y[2],y[3],y[4]})<A)return false;}while(next_permutation(y.begin(),y.end()));
 }while(next_permutation(x.begin(),x.end()));
 return true;
}
vector<T>lists(int d,bool b){
 vector<T>R;T A{};
 auto rec=[&](auto&&f,int n,int r)->void{
  if(n==8){
   E X,Y;for(int j=0;j<3;j++)X.ins(A[j]);for(int j=3;j<8;j++)Y.ins(A[j]);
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
 array<U,32>V{};vector<Atom>R;
 for(U i=0;i<U(k);i++)P.ins(dy(A[n+i],B[n+i]));
 for(U m=1;m<(1u<<k);m++){
  U j=__builtin_ctz(m);U x=V[m&(m-1)]^dy(A[n+j],B[n+j]);V[m]=x;
  U a=0,b=0;bool ok=true;
  for(U i=0;i<4;i++)if(U y=x>>(5*i)&31){a|=1u<<i;if(!b)b=y;else if(b!=y)ok=false;}
  if(ok&&a&&b)R.push_back({a,b});
 }
 return R;
}
struct St{uint64_t raw=0,direct=0,men=0,node=0,leaves=0,pass=0,charts=0;array<uint64_t,8>hist{},numP{};uint64_t flats=0,flatpos=0,datapos=0;};
struct S{
 St&s;const T&a,&b;E old;vector<array<U,5>>H;vector<unsigned>I;vector<U>Z;array<E,128>rest{};vector<Atom>X0,Y0;array<U,128>rg0{},rg1{};
 S(const T&a,const T&b,St&s):s(s),a(a),b(b){
  E P,Q;auto X=atoms(a,b,0,3,P),Y=atoms(a,b,3,5,Q);if(P.r!=3||Q.r!=5)return;++s.raw;
  X0=X;Y0=Y;
  array<U,16>ac{},bc{};
  for(auto[u,v]:X)++ac[u];for(auto[u,v]:Y)++bc[u];
  U cap=0;for(U u:ac)for(U v:bc)if(u&&v)cap+=min(__builtin_ctz(u+1),__builtin_ctz(v+1));
  if(cap<6)return;
  old=P;for(U y:Q.P)old.ins(y);if(old.r!=8)return;++s.direct;
  for(U i=0;i<X.size();i++)for(U j=0;j<Y.size();j++){
   auto[u,v]=X[i];auto[w,z]=Y[j];if(u==w||v==z)continue;
   const auto g=dy(u^w,v^z);if(old.has(g))continue;
   H.push_back({g,dy(u,z),dy(w,v),i,j});
  }
  if(H.size()<8)return;++s.men;for(int j=int(H.size())-1;j>=0;j--){rest[j]=rest[j+1];rest[j].ins(H[j][1]);rg0[j]=rg0[j+1]|(1u<<H[j][3]);rg1[j]=rg1[j+1]|(1u<<H[j][4]);}
  E D=old;for(auto g:H)D.ins(g[1]);if(D.r<14)return;
  for(auto h:H)Z.push_back(h[0]);sort(Z.begin(),Z.end());Z.erase(unique(Z.begin(),Z.end()),Z.end());
  auto n=s.pass;flat(0,E{},old);
  if(s.pass>n){++s.charts;++s.numP[X.size()];}
 }
 void flat(U i,const E&K,const E&L){
  ++s.flats;
  if(K.r>=3){
   E Q=L;U count=0;
   for(auto h:H)if(K.has(h[0]))++count,Q.ins(h[1]);
   if(count>=8){++s.flatpos;if(Q.r>=L.r+6){
    ++s.datapos;++s.pass;++s.hist[K.r];
    if(s.pass<=16){
     cout<<"FLAT A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
     cout<<" rankP2 "<<K.r<<" diag "<<Q.r-L.r<<" geometries "<<count<<" PALETTE";
     for(U x:K.P)if(x)cout<<' '<<x;
     cout<<endl;
    }
   }}
  }
  if(K.r>=6)return;
  for(U j=i;j<Z.size();j++)if(!L.has(Z[j])){
   E P=K,R=L;P.ins(Z[j]);R.ins(Z[j]);bool ok=true;
   // A previous rejected literal atom cannot newly enter this flat; the
   // canonical sequence is the greedy least-source rank-one basis.
   for(U q=0;q<j;q++)if(!K.has(Z[q])&&P.has(Z[q])){ok=false;break;}
   if(ok)flat(j+1,P,R);
  }
 }
 void dfs(U i,const E&K,const E&L){
  ++s.node;
  if(I.size()==8){
   ++s.leaves;if(K.r<3)return;E A,B;
   for(U j:I){auto[u,v]=X0[H[j][3]];A.ins(dy(u,v));auto[w,z]=Y0[H[j][4]];B.ins(dy(w,z));}
   if(A.r<3||B.r<3)return;
   E Q=L;for(U j:I)Q.ins(H[j][1]);if(Q.r<L.r+6)return;
   ++s.pass;++s.hist[K.r];
   if(s.pass<=16){
    cout<<"PASS A";for(auto x:a)cout<<' '<<x;cout<<" B";for(auto x:b)cout<<' '<<x;
    cout<<" rankP2 "<<K.r<<" diag "<<Q.r-L.r<<" chosen";
    for(auto j:I)cout<<' '<<H[j][0]<<','<<H[j][1]<<','<<H[j][2];cout<<endl;
   }
   return;
  }
  const U need=8-I.size();
  if(H.size()-i<need)return;
  U m0=rg0[i],m1=rg1[i]; for(U j:I)m0|=1u<<H[j][3],m1|=1u<<H[j][4];
  if(__builtin_popcount(m0)<3||__builtin_popcount(m1)<3)return;
  const int gap=6-K.r;
  if(gap<=2){
   array<U,128>Z{};U n=0,dep=0;
   for(U j=i;j<H.size();j++){
    U z=K.rem(H[j][0]);if(z)Z[n++]=z;else ++dep;
   }
   if(dep<need){
    if(!gap)return;
    std::sort(Z.begin(),Z.begin()+n);
    array<U,3>M{};
    for(U j=0;j<n;){U k=j+1;while(k<n&&Z[k]==Z[j])++k;
     U v=k-j;for(U h=0;h<3;h++)if(v>M[h])swap(v,M[h]);j=k;
    }
    const U top=gap==1?M[0]:M[0]+M[1]+M[2];
    if(dep+top<need)return;
   }
  }
  E Q=L;for(U j:I)Q.ins(H[j][1]);for(U y:rest[i].P)Q.ins(y);if(Q.r<L.r+6)return;
  for(U j=i;j+8-I.size()<=H.size();j++){
   if(!gap&&!K.has(H[j][0]))continue;
   E P=K,R=L;P.ins(H[j][0]);R.ins(H[j][0]);if(P.r>6||R.r!=8+P.r)continue;
   I.push_back(j);dfs(j+1,P,R);I.pop_back();
  }
 }
};
int main(int argc,char**argv){
 auto A=lists(4,false),B=lists(5,true);St s;U k=0;U lo=1,hi=1000000;if(argc>2)lo=stoi(argv[1]),hi=stoi(argv[2]);
 cerr<<"types A "<<A.size()<<" B "<<B.size()<<endl;
 for(auto a:A){
  if(++k<lo||k>hi)continue;
  for(auto b:B)S V(a,b,s);
  if(k%2==0)cerr<<"progress "<<k<<" direct "<<s.direct<<" menu "<<s.men<<" flats "<<s.flats<<" flat8 "<<s.flatpos<<" datapos "<<s.datapos<<" pass "<<s.pass<<" charts "<<s.charts<<endl;
 }
 cout<<"SUMMARY range "<<lo<<' '<<hi<<" flats "<<s.flats<<" flat8 "<<s.flatpos<<" datapos "<<s.datapos<<" A "<<A.size()<<" B "<<B.size()<<" raw "<<s.raw<<" direct "<<s.direct<<" menu "<<s.men<<" nodes "<<s.node<<" leaves "<<s.leaves<<" pass "<<s.pass<<" charts "<<s.charts<<" ranks";
 for(auto x:s.hist)cout<<' '<<x;cout<<" literal_catalogue_first";for(auto x:s.numP)cout<<' '<<x;cout<<endl;
}
