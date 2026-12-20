#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <set>
#include <map>
#include <regex>
using namespace std;using U=uint32_t;
struct E{array<U,24>P{},Q{};int r=0;
 bool ins(U u,U v=0){while(u){int j=31-__builtin_clz(u);if(P[j])u^=P[j],v^=Q[j];else{P[j]=u;Q[j]=v;++r;return true;}}return false;}
 pair<U,U> solve(U u)const{U v=0;for(int j=23;j>=0;j--)if(u>>j&1)u^=P[j],v^=Q[j];return {u,v};}
};
U pm(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
struct S {uint64_t charts=0,large=0,anchors=0,scalar=0,pairs=0,two=0,three=0,raw10=0,actual=0;map<int,uint64_t>H;};
bool solve(const E&L,S&S0){
 vector<array<U,3>>H,Hraw;vector<U>Hd;vector<array<U,2>>B;
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(!L.solve(pm(a,b)).first)B.push_back({a,b});
 set<array<U,2>>K(B.begin(),B.end());
 for(size_t i=0;i<B.size();i++)for(size_t j=i+1;j<B.size();j++){
  auto a=B[i],b=B[j];if(a[0]==b[0]||a[1]==b[1])continue;
  array<U,2>c{a[0]^b[0],a[1]^b[1]};if(c<=b||!K.contains(c))continue;
  H.push_back({L.solve(pm(a[0],a[1])).second,L.solve(pm(b[0],b[1])).second,L.solve(pm(c[0],c[1])).second});
  Hraw.push_back({a[0]|(a[1]<<4),b[0]|(b[1]<<4),c[0]|(c[1]<<4)});
  Hd.push_back(L.solve(pm(a[0],b[1])).first);
 }
 ++S0.charts;++S0.H[H.size()];if(H.size()<10)return false;assert(H.size()<=31);++S0.large;
 array<array<U,4>,16384>M{};
 for(U v=0;v<16384;v++)for(size_t j=0;j<H.size();j++){
  int n=0;for(U a:H[j])n+=__builtin_parity(v&a);M[v][n]|=1u<<j;
 }
 auto full6=[&](U x){E D;for(;x;x&=x-1)D.ins(Hd[__builtin_ctz(x)]);return D.r==6;};
 bool any=false;
 for(size_t l=0;l<H.size();l++){
  ++S0.anchors;array<vector<U>,8>P;
  array<U,16384>Z{},D{};
  for(U v=1;v<16384;v++){
   U r=0;for(int j=0;j<3;j++)r|=__builtin_parity(v&H[l][j])<<j;if(!r)continue;
   Z[v]=M[v][0];D[v]=M[v][__builtin_popcount(r)];
   U mask=Z[v]|D[v];if(__builtin_popcount(mask)<10||!full6(mask))continue;
   P[r].push_back(v);
  }
  bool ok=true;for(int j=1;j<8;j++)ok&=!P[j].empty();if(!ok)continue;++S0.scalar;
  sort(P[1].begin(),P[1].end());sort(P[2].begin(),P[2].end());sort(P[4].begin(),P[4].end());
  const int zz[3][3]={{1,2,4},{2,4,1},{4,1,2}};
  int j=0;for(int i=1;i<3;i++)if(P[zz[i][0]].size()*P[zz[i][1]].size()<P[zz[j][0]].size()*P[zz[j][1]].size())j=i;
  for(U p:P[zz[j][0]])for(U q:P[zz[j][1]]){
   ++S0.pairs;
   U z=Z[p]&Z[q]&Z[p^q],d=D[p]&D[q]&D[p^q],e=z|d;
   if(__builtin_popcount(e)<10||!full6(e))continue;++S0.two;
   for(U r:P[zz[j][2]]){
    U a=z&Z[r]&Z[p^r]&Z[q^r]&Z[p^q^r], b=d&D[r]&D[p^r]&D[q^r]&D[p^q^r];
    if(__builtin_popcount(a|b)<10||!full6(a|b))continue;++S0.three;
    auto F=[&](U x)->U{return (__builtin_parity(x&p))|(__builtin_parity(x&q)<<1)|(__builtin_parity(x&r)<<2);};
    E R;
    for(U f=a|b;f;f&=f-1){
     const U i=__builtin_ctz(f),flag=(b>>i)&1;
     array<int,3>P{0,1,2};do{
      bool ok=true;for(int j=0;j<3;j++)if(F(H[i][P[j]])!=(flag?1u<<j:0u))ok=false;
      if(!ok)continue;
      auto [t,h]=L.solve(pm(Hraw[i][P[0]]&15,Hraw[i][P[1]]>>4));
      R.ins(t|(F(h)<<20)|(flag<<23));
     }while(next_permutation(P.begin(),P.end()));
    }
    assert(R.r<=10);if(R.r!=10)continue;++S0.raw10;any=true;
    if(S0.raw10<=25)cout<<"TEN anchor "<<l<<" linear "<<p<<' '<<q<<' '<<r<<" sets "<<a<<' '<<b<<endl;
   }
  }
 }
 if(any)++S0.actual;
 return any;
}
int main(int argc,char**argv){
 string line;regex nums("[0-9]+");S S0;set<array<U,24>>Seen;uint64_t raw=0,start=0,end=~0ull;
 if(argc>1)start=stoul(argv[1]);if(argc>2)end=stoul(argv[2]);
 while(getline(cin,line))if(line.starts_with("CLEAN6_FIBRE4 ")){
  string text=line.substr(line.find("ghost ")+6);text=text.substr(0,text.find(" HIGH"));vector<U>V;
  for(sregex_iterator i(text.begin(),text.end(),nums),j;i!=j;i++)V.push_back(stoul(i->str()));
  assert(V.size()==34);E T;
  for(int j=0;j<4;j++)assert(T.ins(pm(1,V[j]),1u<<j));
  for(int j=4;j<34;j+=3)assert(T.ins(pm(V[j]<<1,V[j+1])^pm(1,V[j+2]),1u<<(4+(j-4)/3)));
  assert(T.r==14);
  auto rref=T.P;for(int j=0;j<20;j++)if(rref[j])for(int i=j+1;i<20;i++)if(rref[i]>>j&1)rref[i]^=rref[j];
  if(!Seen.insert(rref).second)continue;
  const auto ri=raw++;if(ri<start||ri>=end)continue;
  if(solve(T,S0))cout<<line<<'\n';
  if(S0.charts%64==0)cout<<"progress "<<ri+1<<" charts "<<S0.charts<<" large "<<S0.large<<" anchors "<<S0.anchors<<" scalar "<<S0.scalar<<" pairs "<<S0.pairs<<" two "<<S0.two<<" three "<<S0.three<<" raw10 "<<S0.raw10<<endl;
 }
 cout<<"SUMMARY raw "<<raw<<" charts "<<S0.charts<<" large "<<S0.large<<" anchors "<<S0.anchors<<" scalar "<<S0.scalar<<" pairs "<<S0.pairs<<" two "<<S0.two<<" three "<<S0.three<<" raw10 "<<S0.raw10<<" actual "<<S0.actual;
 for(auto [r,n]:S0.H)cout<<" lines "<<r<<' '<<n;
 cout<<endl;
}
