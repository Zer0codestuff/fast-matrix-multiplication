#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,21>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U> solve(U a)const{U b=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,b};a^=P[j],b^=Q[j];}return {0,b};}
 bool has(U a)const{return !solve(a).first;}
 U rem(U x)const{for(int j=19;j>=0;j--)if(x>>j&1)x^=P[j];return x;}
};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using T=array<U,9>;using Atom=array<U,2>;
T renorm(const T&A,const T&Order){
 E E0;T r{};
 for(U i=0;i<9;i++){
  U x=A[Order[i]];auto [z,c]=E0.solve(x);if(z){U d=1u<<E0.r;E0.ins(z,c^d);c=d;}
  r[i]=c;
 }
 return r;
}
bool Acanon(const T&A){
 array<U,4>x{0,1,2,3};
 do{
  array<U,5>y{4,5,6,7,8};
  do{if(renorm(A,{x[0],x[1],x[2],x[3],y[0],y[1],y[2],y[3],y[4]})<A)return false;}while(next_permutation(y.begin(),y.end()));
 }while(next_permutation(x.begin(),x.end()));
 return true;
}
vector<T>lists(int d,bool b){
 vector<T>R;T A{};
 auto rec=[&](auto&&f,int n,int r)->void{
  if(n==9){
   E X,Y;for(int j=0;j<4;j++)X.ins(A[j]);for(int j=4;j<9;j++)Y.ins(A[j]);
   if(b){if(r!=5||X.r<3||Y.r!=4)return;}
   else if(r!=4||X.r!=3||Y.r<3||!Acanon(A))return;
   R.push_back(A);return;
  }
  for(U x=1;x<=(1u<<r);x++){
   if(x==(1u<<r)&&r==d)continue;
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
#include "binary425_D623_size34_raw_checker.inc"
struct BHash{size_t operator()(const T&x)const{uint64_t t=0xcbf29ce484222325ULL;for(U u:x)t=(t^u)*0x100000001b3ULL;return t;}};
vector<T> group(const T&A){
 vector<T>R;array<U,4>x{0,1,2,3};
 do{
  array<U,5>y{4,5,6,7,8};
  do{T p{x[0],x[1],x[2],x[3],y[0],y[1],y[2],y[3],y[4]};
   if(renorm(A,p)==A)R.push_back(p);
  }while(next_permutation(y.begin(),y.end()));
 }while(next_permutation(x.begin(),x.end()));
 sort(R.begin(),R.end());assert(R.size());return R;
}
struct St{
 uint64_t raw=0,direct=0,noticed=0,forms=0,menus=0,pre=0,nodes=0,leaves=0,pass=0,clean6=0,charts=0;
 array<uint64_t,8>hist{},rawhist{};
};
struct S{
 St&s;const T&a,&b;E full;vector<array<U,5>>H;
 vector<array<U,3>>V;vector<U>I;int cap=5,cleanMin=6;
 S(const T&a,const T&b,St&s):s(s),a(a),b(b){
  E U0,U1,B0;for(U x:a)U0.ins(x);for(U x:b)B0.ins(x);for(U j=4;j<9;j++)U1.ins(a[j]);
  E P,B1,B0s;for(U j=0;j<4;j++)P.ins(a[j]),B0s.ins(b[j]);for(U j=4;j<9;j++)B1.ins(b[j]);if(B0s.r==4&&U1.r!=3)return;
  if(P.r<3||U0.r<4||U1.r<3||B0.r<5)return;
  E W,Y;auto X=atoms(a,b,0,4,W),Y0=atoms(a,b,4,5,Y);if(W.r!=4||Y.r!=5)return;++s.raw;
  full=W;for(U y:Y.P)full.ins(y);if(full.r!=9)return;++s.direct;
  for(U i=0;i<X.size();i++)for(U j=0;j<Y0.size();j++){
   auto[u,v]=X[i];auto[w,z]=Y0[j];if(u==w||v==z)continue;
   const auto g=dy(u^w,v^z);if(full.has(g))continue;
   H.push_back({g,dy(u,z),dy(w,v),i,j});
  }
  if(H.size()<10)return;++s.noticed;
  const array<Pal,2>P0{Pal(a,b,0,4),Pal(a,b,4,5)};
  auto before=s.pass;
  struct Choice{const Form*f;U a,b;};vector<Choice>K0,K1;
  for(U j=0;j<2;j++)for(const auto&F:P0[j].M[1]){
   E E0,A0,B0;for(U i=0;i<P0[j].X.size();i++)if(!F.f[i])E0.ins(P0[j].X[i][1]);else{
     auto[a,b]=P0[j].X[i];A0.ins(a|16);B0.ins(b|16);
   }
   if(E0.r>=3&&(!j?B0.r>=2:true))(j?K1:K0).push_back({&F,U(A0.r),U(B0.r)});
  }
  for(const auto&ff:K0)for(const auto&gg:K1){const auto&F=*ff.f,&G=*gg.f;
   if(ff.a*gg.b<3||gg.a*ff.b<3)continue;

   ++s.forms;E low=F.low;for(U y:G.low.P)low.ins(y);assert(low.r==7);
   V.clear();E raw=low,clean=low,dirty=low;U n=0,t=0;
   for(auto h:H)if(F.f[h[3]]==G.f[h[4]]){
    U r=F.f[h[3]];V.push_back({h[0],h[1],r});raw.ins(h[1]|(r<<20));if(r)++t,dirty.ins(h[1]|(1u<<20));else clean.ins(h[1]),++n;
   }
   if(V.size()<10||n<U(cleanMin)||!t)continue;++s.menus;
   if(raw.r<17||clean.r<7+cleanMin||dirty.r<10)continue;++s.pre;
   dfs(0,0,E(full),Lbl{},low);
  }
  if(before<s.pass)++s.charts;
 }
 void dfs(U i,U n,const E&K,const Lbl&F,const E&low){
  ++s.nodes;
  U need=10-I.size();
  if(!need){
   if(n<U(cleanMin)||n==10||F.r<3)return;++s.leaves;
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
   P.ins(V[j][0]);if(P.r!=9+Q.r)continue;
   I.push_back(j);dfs(j+1,n+!V[j][2],P,Q,low);I.pop_back();
  }
 }
};
int main(int argc,char**argv){
 auto A=lists(4,false),B=lists(5,true);St s;U k=0,lo=1,hi=1000000;if(argc>2)lo=stoi(argv[1]),hi=stoi(argv[2]);
 std::unordered_map<T,U,BHash>idx;for(U i=0;i<B.size();i++)assert(idx.emplace(B[i],i).second);
 std::map<vector<T>,vector<U>>Seen;uint64_t orbits=0;
 cerr<<"types A "<<A.size()<<" B "<<B.size()<<endl;
 for(auto a:A){
  if(++k<lo||k>hi)continue;
  auto H=group(a);auto [it,fresh]=Seen.try_emplace(H);auto &R=it->second;
  if(fresh){
   vector<bool>seen(B.size());
   for(U q=0;q<B.size();q++)if(!seen[q]){
    R.push_back(q);for(auto p:H){auto x=renorm(B[q],p);auto jt=idx.find(x);assert(jt!=idx.end());seen[jt->second]=true;}
    assert(seen[q]);
   }
  }
  orbits+=R.size();
  for(auto j:R)S V(a,B[j],s);
  if(k%8==0)cerr<<"progress "<<k<<" axis_orbits "<<orbits<<" groups "<<Seen.size()<<" direct "<<s.direct<<" high "<<s.noticed<<" signs "<<s.menus<<" pre "<<s.pre<<" nodes "<<s.nodes<<" pass "<<s.pass<<endl;
 }
 cout<<"SUMMARY range "<<lo<<' '<<hi<<" axis_orbits "<<orbits<<" groups "<<Seen.size()<<" A "<<A.size()<<" B "<<B.size()<<" raw "<<s.raw<<" direct "<<s.direct<<" high "<<s.noticed<<" forms "<<s.forms<<" menus "<<s.menus<<" pre "<<s.pre<<" nodes "<<s.nodes<<" leaves "<<s.leaves<<" pass "<<s.pass<<" charts "<<s.charts<<" ranks";
 for(auto x:s.hist)cout<<' '<<x;cout<<" rawhist_capped7";for(auto x:s.rawhist)cout<<' '<<x;cout<<endl;
}
