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
struct E{array<U,20>P{},Q{};int r=0;
 bool ins(U u,U v=0){while(u){int j=31-__builtin_clz(u);if(P[j])u^=P[j],v^=Q[j];else{P[j]=u;Q[j]=v;++r;return true;}}return false;}
 pair<U,U> solve(U u)const{U v=0;for(int j=19;j>=0;j--)if(u>>j&1)u^=P[j],v^=Q[j];return {u,v};}
};
U pm(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
struct S {uint64_t charts=0,large=0,anchors=0,scalar=0,pairs=0,two=0,actual=0;map<int,uint64_t>H;};
bool solve(const E&L,S&S0){
 vector<array<U,3>>H;vector<array<U,2>>B;
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(!L.solve(pm(a,b)).first)B.push_back({a,b});
 set<array<U,2>>K(B.begin(),B.end());
 for(size_t i=0;i<B.size();i++)for(size_t j=i+1;j<B.size();j++){
  auto a=B[i],b=B[j];if(a[0]==b[0]||a[1]==b[1])continue;
  array<U,2>c{a[0]^b[0],a[1]^b[1]};if(c<=b||!K.contains(c))continue;
  H.push_back({L.solve(pm(a[0],a[1])).second,L.solve(pm(b[0],b[1])).second,L.solve(pm(c[0],c[1])).second});
 }
 ++S0.charts;++S0.H[H.size()];if(H.size()<10)return false;assert(H.size()<=31);++S0.large;
 return true;
}
int main(){
 string line;regex nums("[0-9]+");S S0;
 while(getline(cin,line))if(line.starts_with("CLEAN6_FIBRE4 ")){
  string text=line.substr(line.find("ghost ")+6);text=text.substr(0,text.find(" HIGH"));vector<U>V;
  for(sregex_iterator i(text.begin(),text.end(),nums),j;i!=j;i++)V.push_back(stoul(i->str()));
  assert(V.size()==34);E T;
  for(int j=0;j<4;j++)assert(T.ins(pm(1,V[j]),1u<<j));
  for(int j=4;j<34;j+=3)assert(T.ins(pm(V[j]<<1,V[j+1])^pm(1,V[j+2]),1u<<(4+(j-4)/3)));
  assert(T.r==14);
  if(solve(T,S0)&&S0.large<=20)cout<<line<<'\n';
 }
 cout<<"SUMMARY charts "<<S0.charts<<" large "<<S0.large<<" anchors "<<S0.anchors<<" scalar "<<S0.scalar<<" pairs "<<S0.pairs<<" two "<<S0.two<<" actual "<<S0.actual;
 for(auto [r,n]:S0.H)cout<<" lines "<<r<<' '<<n;
 cout<<endl;
}
