#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <map>
#include <set>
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
uint64_t states=0, edges=0, leaves5=0, bad_catalogue=0, positives=0, selected_orbits=0;
struct Quotient {
 int d, cap;
 array<unsigned,16> U0{};
 set<array<unsigned,15>> seen;
 U outer(int a,unsigned b) const {U z=0;for(int j=0;j<4;j++)if(a>>j&1)z^=U(b)<<(d*j);return z;}
 Quotient(const R&J,const array<unsigned,16>&B):d(m-J.n),cap(d-5){
  int map[16];int n=0;for(int j=0;j<m;j++)if(!J.P[j])map[j]=n++;assert(n==d);
  for(int a:A)for(U p=B[a];p;p&=p-1)U0[a]|=1u<<map[__builtin_ctzll(p)];
 }
 void exact(const R&K,const E&base,const array<unsigned,16>&b){
  ++leaves5;
  vector<unsigned>C;for(int j=0;j<d;j++)if(!K.P[j])C.push_back(1u<<j);assert(C.size()==5);
  for(int a=1;a<16;a++)for(unsigned j=1;j<32;j++){
   unsigned u=0;for(int k=0;k<5;k++)if(j>>k&1)u^=C[k];
   if(!base.rem(outer(a,u))&&u!=b[a]){++bad_catalogue;return;}
  }
  int lines=0;for(auto t:Z)lines+=((b[t.a]^b[t.b])==b[t.c]);++positives;if(lines<10)return;cout<<"LINES "<<lines<<' ';cout<<"CLEAN6_UNIQUE_FULL dim "<<d<<" kernel";for(auto h:K.P)if(h)cout<<' '<<h;
  cout<<" B";for(int a:A)cout<<' '<<a<<':'<<b[a];
  cout<<" lines";for(int i:choice){auto t=Z[i];cout<<" ("<<t.a<<','<<t.b<<','<<t.c<<')';}cout<<endl;
 }
 void dfs(R K){
  array<unsigned,16>b{};
  while(true){
   for(int a:A){b[a]=K.rem(U0[a]);if(!b[a])return;}
   int old=K.n;
   for(size_t i=0;i<A.size();i++)for(size_t j=i+1;j<A.size();j++)if(b[A[i]]==b[A[j]]){
    unsigned c=A[i]^A[j];if(!U0[c])return;
    K.ins(b[A[i]]^b[c]);if(K.n>cap)return;
   }
   if(K.n==old)break;
  }
  array<unsigned,15>key{};assert(d<=15);for(int j=0;j<d;j++)key[j]=K.rem(1u<<j);
  if(!seen.insert(key).second)return;++states;
  for(int f=1;f<16;f++){R P;for(int a:A)if(__builtin_parity(a&f))P.ins(b[a]);if(P.n<5)return;}
  E L;vector<U>B;for(int a:A){auto v=outer(a,b[a]);if(L.ins(v))B.push_back(v);}
  if(L.n<14)return;
  auto V=L;for(int i:choice){auto t=Z[i];V.ins(outer(t.a,b[t.b]));}
  if(V.n<20)return;
  if(K.n==cap){
   if(L.n==14)exact(K,L,b);
   return;
  }
  if(L.n==14){
   vector<unsigned>P;for(int j=0;j<d;j++)if(!K.P[j])P.push_back(1u<<j);
   for(unsigned v=1;v<1u<<P.size();v++){unsigned w=0;for(unsigned x=v;x;x&=x-1)w^=P[__builtin_ctz(x)];auto J=K;J.ins(w);++edges;dfs(J);}
   return;
  }
  U w=0;
  for(unsigned i=1;i<1u<<B.size();i++){
   w^=B[__builtin_ctz(i)];auto J=K;
   for(int j=0;j<4;j++){J.ins((w>>(d*j))&((1u<<d)-1));if(J.n>cap)break;}
   if(J.n<=cap){assert(J.n>K.n);++edges;dfs(J);}
  }
 }
};
void test(const R&J){
 ++leaves;int d=m-J.n;array<unsigned,16> b{};
 for(int i=0;i<m;i++){b[A[i]]=J.rem(1u<<i);if(!b[A[i]]){++zero;return;}}
 for(int f=1;f<16;f++){R L;for(int a:A)if(__builtin_parity(a&f))L.ins(b[a]);if(L.n<5){++active;return;}}
 E K;for(int a:A)K.ins(dy(a,b[a]));
 if(K.n<14||(d==5&&K.n!=14)){++flat;return;}
 if(d==5&&K.n==14)++exact5;
 int before=K.n;
 for(int k:choice){auto t=Z[k];K.ins(dy(t.a,b[t.b]));}
 if(K.n<20||(d==5&&K.n-before!=6)){++hi;return;}
 ++remain;++hist[d];++selected_orbits; Quotient(J,b).dfs(R{});
 if(false){
  cout<<"PASS dim "<<d<<" low "<<before<<" L";for(int i:choice){auto t=Z[i];cout<<" ("<<t.a<<','<<t.b<<','<<t.c<<')';}cout<<" R";for(auto p:J.P)if(p)cout<<' '<<p;cout<<'\n';
 }
}
void dfs(int lo,const R&J){
 if(J.n>m-5){++rankreject;return;}
 if(choice.size()==6){test(J);return;}
 ++internal_nodes;
 for(int j=lo;j+6-int(choice.size())<=int(Z.size());j++){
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
 const int n=Z.size();const unsigned ct=Cb[n][6];vector<uint8_t>seen(ct);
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
 for(U mask=63;mask<1ull<<n;){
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
 cout<<" quotientstates "<<states<<" edges "<<edges<<" leaves5 "<<leaves5<<" badcatalogue "<<bad_catalogue<<" positives "<<positives<<endl;
}
