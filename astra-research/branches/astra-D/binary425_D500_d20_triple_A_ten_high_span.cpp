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
struct S {uint64_t charts=0,large=0,anchors=0,scalar=0,pairs=0,two=0,clean7=0,raw10=0,actual=0;map<int,uint64_t>H;};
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
 array<array<U,4>,8192>M{};
 for(U v=1;v<8192;v++)for(size_t j=0;j<H.size();j++){
  int n=0;for(U a:H[j])n+=__builtin_parity(v&a);M[v][n]|=1u<<j;
 }
 bool any=false;
 for(size_t l=0;l<H.size();l++){
  ++S0.anchors;vector<U>C;array<bool,8192>allowed{};array<U,8192>w{};
  for(U v=1;v<8192;v++){
   int c=0;for(U a:H[l])c+=__builtin_parity(v&a);
   if(c==0||__builtin_popcount(M[v][0]|M[v][c])<10)continue;
   C.push_back(v);allowed[v]=true;w[v]=c;
  }
  S0.scalar+=C.size();
  for(size_t i=0;i<C.size();i++)for(size_t j=i+1;j<C.size();j++){
   const U p=C[i],q=C[j],r=p^q;if(r<=q||!allowed[r])continue;++S0.pairs;
   U clean=M[p][0]&M[q][0]&M[r][0],dirty=M[p][w[p]]&M[q][w[q]]&M[r][w[r]];
   if(__builtin_popcount(clean|dirty)<10)continue;
   ++S0.two;
   E HH;for(U x=clean|dirty;x;x&=x-1)HH.ins(Hd[__builtin_ctz(x)]);
   if(HH.r!=7)continue;++S0.clean7;
   auto F=[&](U x)->U{return (__builtin_parity(x&p))|(__builtin_parity(x&q)<<1);};
   const array<U,3> G{F(H[l][0]),F(H[l][1]),F(H[l][2])};
   E R;
   for(U S=clean|dirty;S;S&=S-1){
    const U i=__builtin_ctz(S);const U flag=(dirty>>i)&1;
    array<int,3>P{0,1,2};
    do{
     bool ok=true;for(int u=0;u<3;u++)if(F(H[i][P[u]])!=(flag?G[u]:0u))ok=false;
     if(!ok)continue;
     auto [a,b]=L.solve(pm(Hraw[i][P[0]]&15,Hraw[i][P[1]]>>4));
     R.ins(a|(F(b)<<20)|(flag<<22));
    }while(next_permutation(P.begin(),P.end()));
   }
   if(R.r!=10){assert(R.r<10);continue;}++S0.raw10;any=true;
   if(S0.raw10<=25)cout<<"TEN anchor "<<l<<" linear "<<p<<' '<<q<<' '<<r<<" sets "<<clean<<' '<<dirty<<endl;
  }
 }
 if(any)++S0.actual;
 return any;
}
int main(){
 string line;regex nums("[0-9]+");S S0;
 while(getline(cin,line))if(line.starts_with("CLEAN7_FIBRE3 ")){
  string text=line.substr(line.find("ghost ")+6);text=text.substr(0,text.find(" HIGH"));vector<U>V;
  for(sregex_iterator i(text.begin(),text.end(),nums),j;i!=j;i++)V.push_back(stoul(i->str()));
  assert(V.size()==33);E T;
  for(int j=0;j<3;j++)assert(T.ins(pm(1,V[j]),1u<<j));
  for(int j=3;j<33;j+=3)assert(T.ins(pm(V[j]<<1,V[j+1])^pm(1,V[j+2]),1u<<(3+(j-3)/3)));
  assert(T.r==13);
  solve(T,S0);
 }
 cout<<"SUMMARY charts "<<S0.charts<<" large "<<S0.large<<" anchors "<<S0.anchors<<" scalar "<<S0.scalar<<" pairs "<<S0.pairs<<" two "<<S0.two<<" clean7 "<<S0.clean7<<" raw10 "<<S0.raw10<<" actual "<<S0.actual;
 for(auto [r,n]:S0.H)cout<<" lines "<<r<<' '<<n;
 cout<<endl;
}
