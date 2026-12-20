#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <regex>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,20>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){U j=31-__builtin_clz(a);assert(j<20);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U>solve(U a)const{U b=0;for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j],b^=Q[j];return {a,b};}
 U rem(U x)const{return solve(x).first;}
};
U pm(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=a>>i&1?b<<(4*i):0;return z;}
struct Atom{U a,b,p;};
struct High{U X,Y,Z,d,s;};
struct St{uint64_t read=0,charts=0,bases=0,sections=0,graphs=0,withpair=0,pairs=0,high8=0;};
struct Chart{
 vector<Atom>V;vector<High>H;array<array<U,32>,16>Ind{};array<array<U,16>,16>D{},C{};
 vector<array<U,3>>Tag;array<W,16>shear{};vector<U>B;
 unordered_set<W>Seen;St&S;
 Chart(const vector<array<U,2>>&A,St&S):S(S){
  E P;for(auto [a,b]:A)if(b>1&&!(b&1))P.ins(pm(a,b>>1));assert(P.r==10);
  E N;U k=0;for(U p:P.P)if(p)N.ins(p,1u<<k++);
  for(U a=1;a<16;a++)for(U b=0;b<16;b++){auto [z,v]=N.solve(pm(a,b));D[a][b]=z;C[a][b]=v;}
  for(auto [a,b]:A)if(b>1&&!(b&1)){
   const U p=C[a][b>>1];assert(p&&!D[a][b>>1]);V.push_back({a,b>>1,p});
  }
  for(U i=0;i<A.size();i++){auto [a,b]=A[i];Ind[a][b]=i+1;Tag.push_back({C[a][b>>1],(b&1)?a:0,a});}
  for(U i=0;i<A.size();i++)for(U j=0;j<A.size();j++)if(i!=j){
   auto [a,b]=A[i];auto [u,v]=A[j];if(a==u||b==v)continue;
   U o=Ind[a^u][b^v];if(!o)continue;
   H.push_back({i,j,o-1,D[a][v>>1],(v&1?a:0)|(C[a][v>>1]<<4)});
  }
  // Masks of the global B-shear action in the graph basis.
  for(U eta=1;eta<16;eta++){
   E P;for(const auto&o:V)P.ins(o.p,__builtin_parity(o.b&eta)?o.a:0);
   assert(P.r==10);
   W key=0;for(U j=0;j<10;j++){auto [r,v]=P.solve(1u<<j);assert(!r);key|=W(v)<<(4*j);}
   shear[eta]=key;
  }
 }
 void probe(W f){
  ++S.graphs;
  array<U,1024>F{};for(U u=1;u<1024;u++)F[u]=F[u&(u-1)]^(f>>(4*__builtin_ctz(u))&15);
  array<U,16>Pair{};vector<U>res;
  for(auto [p,a,u]:Tag){U z=F[p]^a;res.push_back(z);if(z)Pair[u]|=1u<<z;}
  set<U>V;
  for(U i=1;i<16;i++)for(U x=Pair[i];x;x&=x-1)for(U y=Pair[i]^(x&-x);y;y&=y-1){
   U a=__builtin_ctz(x),b=__builtin_ctz(y);if(a!=b)V.insert(a|(b<<4));
  }
  if(V.size()<2)return;
  vector<array<U,4>>Cand;
  for(U p:V)for(U q:V){
   const U d=p&15,d1=p>>4,e=q&15,e1=q>>4;
   E R;for(U v:{d,d1,e,e1})R.ins(v);
   if(R.r!=4)continue;Cand.push_back({d|(d1<<4),e|(e1<<4),d^d1,e^e1});
  }
  if(Cand.empty())return;++S.withpair;
  map<U,vector<U>>H0;
  for(const auto&h:H){
   const U bit=res[h.X]|(res[h.Y]<<4)|(res[h.Z]<<8);
   U value=(h.d<<4)|((h.s&15)^F[h.s>>4]);
   H0[bit].push_back(value);
  }
  for(auto R:Cand){++S.pairs;
   const U p=R[0]<<4,q=(R[1]&15)|((R[1]>>4)<<8);
   E A;A.ins(R[2]);A.ins(R[3]);
   for(U k:{0u,p,q,p^q}){auto X=H0.find(k);if(X!=H0.end())for(U z:X->second)A.ins(z);}
   if(A.r<10)continue;assert(A.r==10);++S.high8;
   if(S.high8<=25)cout<<"GRAPH-RANK8 "<<S.charts<<" map "<<f<<" flags "<<p<<' '<<q<<endl;
  }
 }
 void finish(){
  ++S.bases;array<U,10>Z{};E T;
  U lo=0;for(U j=0;j<10;j++){const auto&a=V[B[j]];U n=T.r;T.ins(a.b);if(T.r==n)Z[lo++]=j;}
  assert(lo==6&&T.r==4);
  // Coefficients of each canonical projected basis vector in the chosen actual generator basis.
  E P;for(U j=0;j<10;j++)P.ins(V[B[j]].p,1u<<j);assert(P.r==10);
  array<W,6>A{};
  for(U j=0;j<10;j++){
   auto [r,m]=P.solve(1u<<j);assert(!r);
   for(U h=0;h<6;h++)if(m>>Z[h]&1)A[h]^=W(V[B[Z[h]]].a)<<(4*j);
  }
  array<W,64>R{};
  for(U x=0;x<64;x++){
   if(x)R[x]=R[x&(x-1)]^A[__builtin_ctz(x)];
   W key=R[x];for(W y:shear)key=min(key,R[x]^y);++S.sections;
   if(Seen.insert(key).second)probe(key);
  }
 }
 void dfs(U j,E P){
  if(P.r==10){finish();return;}
  for(U i=j;i+10-P.r<=V.size();i++)if(P.rem(V[i].p)){
   E Q=P;Q.ins(V[i].p);B.push_back(i);dfs(i+1,Q);B.pop_back();
  }
 }
};
int main(){
 St S;string line;regex get("([0-9]+),([0-9]+)");
 while(getline(cin,line)){
  if(!line.starts_with("CLEAN14 "))continue;++S.read;
  auto X=line.substr(line.find(" ATOMS")+6);vector<array<U,2>>C;
  for(sregex_iterator i(X.begin(),X.end(),get),j;i!=j;i++)C.push_back({U(stoul((*i)[1])),U(stoul((*i)[2]))});
  ++S.charts;Chart G(C,S);G.dfs(0,E{});
  if(S.charts%4==0)cout<<"progress charts "<<S.charts<<" bases "<<S.bases<<" sections "<<S.sections<<" graphs "<<S.graphs<<" withpair "<<S.withpair<<" pairs "<<S.pairs<<" high8 "<<S.high8<<endl;
 }
 cout<<"SUMMARY read "<<S.read<<" charts "<<S.charts<<" bases "<<S.bases<<" sections "<<S.sections<<" graphs "<<S.graphs<<" withpair "<<S.withpair<<" pairs "<<S.pairs<<" high8 "<<S.high8<<endl;
}
