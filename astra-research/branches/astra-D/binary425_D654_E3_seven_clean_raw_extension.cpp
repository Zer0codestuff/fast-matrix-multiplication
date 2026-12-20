#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <regex>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,21>P{};int r=0;
 void ins(U x){while(x){int j=31-__builtin_clz(x);if(P[j])x^=P[j];else{P[j]=x;++r;return;}}}
 U rem(U x)const{for(int j=20;j>=0;j--)if(x>>j&1)x^=P[j];return x;}
};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using T=array<U,21>;
T rr(T R){for(U j=0;j<21;j++)if(R[j])for(U i=j+1;i<21;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
struct H{W f;U d;};
int main(){
 string l;regex get("[0-9]+");uint64_t read=0,charts=0,menus=0,passed=0,geo=0,good=0;
 array<uint64_t,11>hist{};map<array<T,3>,bool>seen;
 while(getline(cin,l))if(l.starts_with("PASS ")){
  ++read;auto p=l.find("rankP2 ");vector<U>V;
  for(sregex_iterator i(l.begin(),l.end(),get),j;i!=j;i++)V.push_back(stoul(i->str()));
  // The text label rankP2 contributes its final digit as V[14], then rank 4, then raw diag 7.
  assert(V.size()==17+3*7&&V[14]==2&&V[15]==4&&V[16]==7);
  E X,Y,Z;
  for(U i=0;i<3;i++)X.ins(dy(V[i],V[7+i]));for(U i=3;i<7;i++)Y.ins(dy(V[i],V[7+i]));
  for(U i=0;i<7;i++)Z.ins(V[17+3*i]);
  assert(X.r==3&&Y.r==4&&Z.r==4);
  if(!seen.emplace(array<T,3>{rr(X.P),rr(Y.P),rr(Z.P)},true).second)continue;++charts;
  E L=X;for(U x:Y.P)L.ins(x);for(U x:Z.P)L.ins(x);assert(L.r==11);
  array<array<U,32>,16>DX{},DY{},DZ{},DL{};
  for(U a=1;a<16;a++)for(U b=1;b<32;b++){
   U d=dy(a,b);DX[a][b]=X.rem(d);DY[a][b]=Y.rem(d);DZ[a][b]=Z.rem(d);DL[a][b]=L.rem(d);
  }
  E Clean;unordered_map<W,E>F;
  for(U a=1;a<16;a++)for(U u=1;u<16;u++)if(u!=a)for(U b=1;b<32;b++)for(U v=1;v<32;v++)if(b!=v){
   U x=DX[a][b],y=DY[u][v],z=DZ[a^u][b^v];
   U d=DL[a][v];++geo;
   if(!(x|y|z)){Clean.ins(d);continue;}
   if(!x||!y||!z)continue;
   const U p=DL[a][b],q=DL[u][v],r=DL[a^u][b^v];
   if(!p||!q||!r||p==q||p==r||q==r||(p^q^r)==0)continue;
   ++good;F[W(x)|(W(y)<<20)|(W(z)<<40)].ins(d|(1u<<20));
  }
  assert(Clean.r>=7);
  for(auto&[f,e]:F){++menus;E R=Clean;for(U x:e.P)R.ins(x);assert(R.r<=10);++hist[R.r];if(R.r==10){++passed;cout<<"RAW_TEN_CANDIDATE chart "<<charts<<" flags "<<f<<endl;}}
 }
 cout<<"SUMMARY read "<<read<<" charts "<<charts<<" geo "<<geo<<" E3_independent "<<good<<" flags "<<menus<<" pass "<<passed<<" hist";
 for(auto x:hist)cout<<' '<<x;cout<<endl;
}
