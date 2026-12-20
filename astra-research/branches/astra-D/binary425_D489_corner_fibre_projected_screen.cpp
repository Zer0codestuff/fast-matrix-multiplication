#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <vector>
#include <map>
using namespace std;using U=uint32_t;
struct E{array<U,15>P{};int r=0;
 bool ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return true;}}return false;}
 U rem(U a)const{for(int j=14;j>=0;j--)if(a>>j&1)a^=P[j];return a;}
};
U pm(U a,U b){U z=0;for(int j=0;j<3;j++)if(a>>j&1)z|=b<<(5*j);return z;}
struct T{U a,b;vector<U>d;};
int main(){
 uint64_t charts=0,ray=0,hit=0,mark=0;string s;map<int,uint64_t>H;
 while(getline(cin,s))if(s.starts_with("PASS ")){
  vector<U>X;istringstream I(s.substr(5));U u;while(I>>u)X.push_back(u);assert(X.size()==22);++charts;
  E L;for(int j=0;j<11;j++)assert(L.ins(pm(X[2*j],X[2*j+1])));
  array<U,8>A{};array<U,32>B{};array<array<int,32>,8>id{};vector<T>menu;
  for(U a=1;a<8;a++)for(U b=1;b<32;b++)if(!L.rem(pm(a,b))){A[a]|=1u<<b;B[b]|=1u<<a;id[a][b]=menu.size();menu.push_back({a,b,{}});}
  U g=0;
  for(U b=1;b<32;b++)if(__builtin_popcount(B[b])>=3){
   bool local=false;
   for(U q=B[b];q;q&=q-1)if(__builtin_popcount(A[__builtin_ctz(q)])>=3){local=true;break;}
   if(local)g|=1u<<b;
  }
  if(!g)continue;++ray;
  for(int i=0;i<int(menu.size());i++)for(int j=i+1;j<int(menu.size());j++){
   const auto a=menu[i],b=menu[j];if(a.a==b.a||a.b==b.b||!(A[a.a^b.a]>>(a.b^b.b)&1))continue;
   const int k=id[a.a^b.a][a.b^b.b];if(k<=j)continue;
   U z=L.rem(pm(a.a,b.b));if(!z)continue;
   for(int t:{i,j,k})menu[t].d.push_back(z);
  }
  U yes=0;
  for(size_t i=0;i<menu.size();i++)if(!menu[i].d.empty())for(size_t j=i+1;j<menu.size();j++)if(!menu[j].d.empty()){
   const auto&a=menu[i];const auto&b=menu[j];if(a.a==b.a||a.b==b.b)continue;
   U h=g&~(1u<<a.b)&~(1u<<b.b)&~(1u<<(a.b^b.b));if(!h)continue;
   E Z;for(U u:a.d)Z.ins(u);for(U v:b.d)Z.ins(v);if(Z.r==4)yes|=h;
  }
  if(!yes)continue;++hit;mark+=__builtin_popcount(yes);++H[__builtin_popcount(yes)];cout<<s<<" B0 "<<yes<<'\n';
 }
 cout<<"SUMMARY charts "<<charts<<" fibre_and_line "<<ray<<" corner_candidates "<<hit<<" marked "<<mark;
 for(auto [k,v]:H)cout<<" count"<<k<<' '<<v;
 cout<<endl;
}
