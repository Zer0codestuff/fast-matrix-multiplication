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
struct S {uint64_t raw=0,charts=0,anchors=0,lists=0,pairs=0,three=0,raw10=0,actual=0;map<int,uint64_t>H;};
bool solve(const array<U,16>&B,S&S0){
 E L;for(U a=1;a<16;a++)if(B[a])L.ins(pm(a,B[a]),1u<<L.r);
 assert(L.r==14);
 vector<array<U,3>>H,Hraw;vector<U>Hd;
 for(U a=1;a<16;a++)for(U b=a+1;b<16;b++)if(B[a]&&B[b]&&b<(a^b)&&B[a^b]&&(B[a]^B[b])==B[a^b]){
  U c=a^b;
  H.push_back({L.solve(pm(a,B[a])).second,L.solve(pm(b,B[b])).second,L.solve(pm(c,B[c])).second});
  Hraw.push_back({a|(B[a]<<4),b|(B[b]<<4),c|(B[c]<<4)});
  Hd.push_back(L.solve(pm(a,B[b])).first);
 }
 ++S0.charts;++S0.H[H.size()];if(H.size()<10)return false;assert(H.size()<=16);
 array<array<U,4>,16384>M{};
 for(U v=1;v<16384;v++)for(size_t j=0;j<H.size();j++){
  int n=0;for(U a:H[j])n+=__builtin_parity(v&a);M[v][n]|=1u<<j;
 }
 bool any=false;
 for(U pick=0;pick<1u<<H.size();pick++)if(__builtin_popcount(pick)==10){
  E Hi;for(U u=pick;u;u&=u-1)Hi.ins(Hd[__builtin_ctz(u)]);if(Hi.r!=6)continue;
  for(U w=pick;w;w&=w-1){
   const size_t l=__builtin_ctz(w);++S0.anchors;
   map<U,array<vector<U>,8>>C;
   array<U,16384>wf{};
   for(U v=1;v<16384;v++){
    U r=0;for(int j=0;j<3;j++)r|=__builtin_parity(v&H[l][j])<<j;if(!r)continue;
    int n=__builtin_popcount(r);
    if(pick&~(M[v][0]|M[v][n]))continue;
    const U f=pick&M[v][n];wf[v]=f;assert(f>>l&1);
    C[f][r].push_back(v);
   }
   for(const auto &[d,K]:C){
    bool ok=true;for(int j=1;j<8;j++)ok&=!K[j].empty();if(!ok)continue;++S0.lists;
    for(U p:K[1])for(U q:K[2]){
     if(wf[p^q]!=d)continue;++S0.pairs;
     for(U r:K[4])if(wf[p^r]==d&&wf[q^r]==d&&wf[p^q^r]==d){
      ++S0.three;
      auto F=[&](U x)->U{return (__builtin_parity(x&p))|(__builtin_parity(x&q)<<1)|(__builtin_parity(x&r)<<2);};
      E R;for(U f=pick;f;f&=f-1){
       const U i=__builtin_ctz(f),flag=(d>>i)&1;
       array<int,3>P{0,1,2};
       do{
        bool ok=true;for(int j=0;j<3;j++)if(F(H[i][P[j]])!=(flag?1u<<j:0u))ok=false;
        if(!ok)continue;
        auto [a,b]=L.solve(pm(Hraw[i][P[0]]&15,Hraw[i][P[1]]>>4));
        R.ins(a|(F(b)<<20)|(flag<<23));
       }while(next_permutation(P.begin(),P.end()));
      }
      if(R.r!=10){assert(R.r<10);continue;}++S0.raw10;any=true;
      if(S0.raw10<=25)cout<<"TEN anchor "<<l<<" linear "<<p<<' '<<q<<' '<<r<<" sets "<<pick<<' '<<d<<endl;
     }
    }
   }
  }
 }
 if(any)++S0.actual;
 return any;
}
int main(){
 string line;regex nums("([0-9]+):([0-9]+)");S S0;set<array<U,16>>seen;
 while(getline(cin,line))if(line.starts_with("LINES ")){
  ++S0.raw;
  array<U,16>A{},B{};for(sregex_iterator i(line.begin(),line.end(),nums),j;i!=j;i++)A[stoul((*i)[1].str())]=stoul((*i)[2].str());
  E T;for(U a=1;a<16;a++)if(A[a])T.ins(A[a],1u<<T.r);assert(T.r==5);
  for(U a=1;a<16;a++)if(A[a]){auto [x,b]=T.solve(A[a]);assert(!x);B[a]=b;}
  if(!seen.insert(B).second)continue;
  solve(B,S0);
 }
 cout<<"SUMMARY raw "<<S0.raw<<" charts "<<S0.charts<<" anchors "<<S0.anchors<<" lists "<<S0.lists<<" pairs "<<S0.pairs<<" three "<<S0.three<<" raw10 "<<S0.raw10<<" actual "<<S0.actual;
 for(auto [r,n]:S0.H)cout<<" lines "<<r<<' '<<n;
 cout<<endl;
}
