#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <map>
using namespace std;using U=uint64_t;
struct E{
 array<U,64>P{};int n=0;
 bool ins(U u){while(u){int j=63-__builtin_clzll(u);if(P[j])u^=P[j];else{P[j]=u;++n;return true;}}return false;}
 U rem(U u)const{for(int j=63;j>=0;j--)if(u>>j&1)u^=P[j];return u;}
};
struct R{
 array<unsigned,16>P{};int n=0;
 bool ins(unsigned u){while(u){int j=31-__builtin_clz(u);if(P[j])u^=P[j];else{P[j]=u;++n;return true;}}return false;}
 unsigned rem(unsigned u)const{for(int j=15;j>=0;j--)if(u>>j&1)u^=P[j];return u;}
};
struct T{int a,b,c;unsigned w;};
vector<T>Z;vector<int>A;vector<int>choice,ids;
int m,goal;
uint64_t leaves=0,rankreject=0,zero=0,active=0,flat=0,hi=0,exact5=0,remain=0,internal_nodes=0, quotientcount=0, wrongcat=0, exactquot=0;
map<int,uint64_t>hist;
U dy(int a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z^=b<<(m*j);return z;}
void exact_lines(const R&J,const array<unsigned,16>&B){
 vector<unsigned> q;for(int i=0;i<m;i++)if(!J.P[i])q.push_back(1u<<i);assert(q.size()==6);
 for(unsigned mask=1;mask<64;mask++){
  unsigned v=0;for(int j=0;j<6;j++)if(mask>>j&1)v^=q[j];int p=31-__builtin_clz(v);++quotientcount;
  array<unsigned,16>b=B;bool valid=true;
  for(int a:A){if(b[a]>>p&1)b[a]^=v;if(!b[a])valid=false;}
  if(!valid)continue;
  E P;for(int a:A)P.ins(dy(a,b[a]));if(P.n!=12)continue;
  auto Q=P;for(int i:choice){auto t=Z[i];Q.ins(dy(t.a,b[t.b]));}if(Q.n!=20)continue;
  vector<unsigned>C;for(auto u:q)if(u!=(1u<<p))C.push_back(u);assert(C.size()==5);
  for(int a=1;a<16&&valid;a++)for(unsigned j=1;j<32;j++){
   unsigned u=0;for(int k=0;k<5;k++)if(j>>k&1)u^=C[k];
   if(!P.rem(dy(a,u))&&u!=b[a]){valid=false;break;}
  }
  if(!valid){++wrongcat;continue;}
  ++exactquot;cout<<"CLEAN8_FULL dim6 kernel "<<v<<" B";for(int a:A)cout<<' '<<a<<':'<<b[a];
  cout<<" lines";for(int i:choice){auto t=Z[i];cout<<" ("<<t.a<<','<<t.b<<','<<t.c<<')';}cout<<endl;
 }
}
void test(const R&J){
 ++leaves;int d=m-J.n;array<unsigned,16> b{};
 for(int i=0;i<m;i++){b[A[i]]=J.rem(1u<<i);if(!b[A[i]]){++zero;return;}}
 for(int f=1;f<16;f++){R L;for(int a:A)if(__builtin_parity(a&f))L.ins(b[a]);if(L.n<5){++active;return;}}
 E K;for(int a:A)K.ins(dy(a,b[a]));
 if(K.n<12||(d==5&&K.n!=12)){++flat;return;}
 if(d==5&&K.n==12)++exact5;
 int before=K.n;
 for(int k:choice){auto t=Z[k];K.ins(dy(t.a,b[t.b]));}
 if(K.n<20||(d==5&&K.n-before!=8)){++hi;return;}
 ++remain;++hist[d];if(d==6)exact_lines(J,b);
 if(remain<=100||d==5){
  cout<<"PASS dim "<<d<<" low "<<before<<" L";for(int i:choice){auto t=Z[i];cout<<" ("<<t.a<<','<<t.b<<','<<t.c<<')';}cout<<" R";for(auto p:J.P)if(p)cout<<' '<<p;cout<<'\n';
 }
}
void dfs(int lo,const R&J){
 if(J.n>m-5){++rankreject;return;}
 if(choice.size()==8){test(J);return;}
 ++internal_nodes;
 for(int j=lo;j+8-int(choice.size())<=int(Z.size());j++){
  auto V=J;V.ins(Z[j].w);choice.push_back(j);dfs(j+1,V);choice.pop_back();
 }
}
int main(int argc,char**argv){
 m=stoi(argv[1]);int lo=stoi(argv[2]),hi0=stoi(argv[3]);array<unsigned,16> id{};
 for(int a=16-m;a<=15;a++){id[a]=1u<<A.size();A.push_back(a);}
 assert(int(A.size())==m);
 for(int a:A)for(int b:A)if(a<b&&b<(a^b)&&id[a^b])Z.push_back({a,b,a^b,id[a]^id[b]^id[a^b]});
 cout<<"SET "<<m<<" LINES "<<Z.size()<<endl;
 for(int k=lo;k<int(Z.size())&&k<hi0;k++){
  R J;J.ins(Z[k].w);choice.push_back(k);dfs(k+1,J);choice.pop_back();
  cout<<"progress "<<k+1<<" leaves "<<leaves<<" remain "<<remain<<" exact5 "<<exact5<<endl;
 }
 cout<<"SUMMARY "<<m<<" seeds "<<lo<<' '<<hi0<<" leaves "<<leaves<<" rankreject "<<rankreject<<" zero "<<zero<<" active "<<active<<" flat "<<flat<<" high "<<hi<<" exact5 "<<exact5<<" remain "<<remain;
 for(auto [d,n]:hist)cout<<" dim "<<d<<' '<<n;
 cout<<" quotientcount "<<quotientcount<<" wrongcatalogue "<<wrongcat<<" exactquot "<<exactquot<<endl;
}
