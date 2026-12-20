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
uint64_t leaves=0,rankreject=0,zero=0,active=0,flat=0,hi=0,exact5=0,remain=0,internal_nodes=0;
map<int,uint64_t>hist;
U dy(int a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z^=b<<(m*j);return z;}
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
 ++remain;++hist[d];
 if(true){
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

unsigned Cb[36][9];
unsigned index_comb(U w){
 unsigned n=0,j=1;for(;w;w&=w-1)n+=Cb[__builtin_ctzll(w)][j++];return n;
}
int main(int argc,char**argv){
 m=stoi(argv[1]);array<unsigned,16> id{};array<array<int,16>,16> index{};for(auto&r:index)r.fill(-1);
 for(int a=16-m;a<=15;a++){id[a]=1u<<A.size();A.push_back(a);}
 assert(int(A.size())==m);
 for(int a:A)for(int b:A)if(a<b&&b<(a^b)&&id[a^b]){
  int c=a^b,p=Z.size();
  for(auto u:{a,b,c})for(auto v:{a,b,c})if(u!=v)index[u][v]=p;
  Z.push_back({a,b,c,id[a]^id[b]^id[c]});
 }
 Cb[0][0]=1;for(int a=1;a<36;a++){Cb[a][0]=1;for(int k=1;k<=8;k++)Cb[a][k]=Cb[a-1][k-1]+Cb[a-1][k];}
 const int n=Z.size();const unsigned ct=Cb[n][8];vector<uint8_t>seen(ct);
 vector<array<U,35>>perms;
 for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++)if(a!=b)
  for(unsigned c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))
   for(unsigned d=1;d<16;d++){
    array<unsigned,16>g{};array<unsigned,4>h{a,b,c,d};bool ok=true;
    for(unsigned u=1;u<16;u++){g[u]=g[u&(u-1)]^h[__builtin_ctz(u)];if(!g[u]){ok=false;break;}}
    if(!ok)continue;for(int u:A)if(!id[g[u]]){ok=false;break;}if(!ok)continue;
    array<U,35>P{};for(int i=0;i<n;i++){auto t=Z[i];assert(index[g[t.a]][g[t.b]]>=0);P[i]=1ull<<index[g[t.a]][g[t.b]];}perms.push_back(P);
   }
 cout<<"ORBITSET "<<m<<" LINES "<<n<<" subsets "<<ct<<" group "<<perms.size()<<endl;
 uint64_t orbits=0,measure=0;
 for(U mask=255;mask<1ull<<n;){
  unsigned r=index_comb(mask);
  if(!seen[r]){
   ++orbits;
   choice.clear();for(U w=mask;w;w&=w-1)choice.push_back(__builtin_ctzll(w));
   for(const auto&P:perms){U v=0;for(int j:choice)v|=P[j];auto h=index_comb(v);if(!seen[h]){seen[h]=1;++measure;}}
   R J;for(auto j:choice)J.ins(Z[j].w);
   if(J.n>m-5)++rankreject;else test(J);
  }
  const U low=mask&-mask,rip=mask+low;mask=(((rip^mask)>>2)/low)|rip;
 }
 assert(measure==ct);
 cout<<"SUMMARY "<<m<<" orbit representatives "<<orbits<<" subsets "<<measure<<" leaves "<<leaves<<" rankreject "<<rankreject<<" zero "<<zero<<" active "<<active<<" flat "<<flat<<" high "<<hi<<" exact5 "<<exact5<<" remain "<<remain;
 for(auto [d,n]:hist)cout<<" dim "<<d<<' '<<n;
 cout<<endl;
}
