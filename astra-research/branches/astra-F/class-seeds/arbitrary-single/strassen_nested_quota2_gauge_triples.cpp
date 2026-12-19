// Build all three-point native-quotient cosets with pairwise rank-two differences.
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;using X=uint32_t;using Q=std::array<W,3>;using Leaf=std::array<U,7>;
struct Hash {size_t operator()(Q x)const{W a=x[0]^(x[1]*0xa0761d6478bd642fULL)^(x[2]*0xe7037ed1a0b428dbULL);a^=a>>29;return (a*0x2127599bf4325c37ULL)^(a>>47);}};
struct Pt{unsigned a,b;};
X ident(Pt r){return (X(r.a)<<16)|r.b;} Pt pt(X x){return {x>>16,x&65535};}
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
std::array<W,65536>members{};
std::array<std::array<U,65536>,36> res{};
std::array<std::array<unsigned char,16>,16>D{};
Leaf block(Pt p){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(p.a>>(4*i))&15][(p.b>>(4*j))&15];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=2)return 1;
 std::array<U,16>P{};std::array<unsigned,16>idx{};std::array<Pt,7>F;
 for(unsigned i=0;i<7;i++){
   unsigned a,b;if(!(std::cin>>a>>b))return 2;F[i]={a,b};U x=mat(a,b);unsigned y=1<<i;
   while(x){unsigned h=31-__builtin_clz(x);if(!P[h]){P[h]=x;idx[h]=y;break;}x^=P[h];y^=idx[h];}
   if(!x)return 3;
 }
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  U x=mat(a,b);unsigned y=0;
  for(int j=15;j>=0;j--)if((x>>j&1)&&P[j]){x^=P[j];y^=idx[j];}D[a][b]=y;
 }
 unsigned n;std::cin>>n;if(n!=36)return 4;
 for(unsigned u=0;u<n;u++){
  std::array<U,7>X;for(U&t:X)std::cin>>t;
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=X[j];if(members[x]>>u&1)return 5;members[x]|=W(1)<<u;}
  U G[16]={};for(U z:X){while(z){unsigned j=31-__builtin_clz(z);if(!G[j]){G[j]=z;break;}z^=G[j];}if(!z)return 6;}
  for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++){
    const U f=mat(a,b);U y=f;for(int i=15;i>=0;i--)if(y>>i&1)y^=G[i];res[u][f]=y;
  }
 }
 auto print=[](Q q,std::array<Pt,3>t,std::array<W,7>L){for(W u:q)std::cout<<u<<' ';for(auto p:t)std::cout<<p.a<<' '<<p.b<<' ';for(W u:L)std::cout<<u<<' ';std::cout<<'\n';};
 std::ifstream I(argv[1]);unsigned a,b,c,d;Q q;
 std::unordered_map<Q,std::vector<std::pair<X,X>>,Hash>G;std::unordered_map<X,Leaf>cache;
 while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){
  if(q==Q{})continue;const X x=ident({a,b}),y=ident({c,d});G[q].push_back({x,y});
  if(!cache.count(x))cache.emplace(x,block({a,b}));if(!cache.count(y))cache.emplace(y,block({c,d}));
 }
 W tri=0,yes=0,cls=0,zero_counter=0,max_tri=0;
 for(auto &[q,edges]:G){
  std::unordered_map<X,std::set<X>>H;
  for(auto [x,y]:edges){if(x>y)std::swap(x,y);H[x].insert(y);}
  W k=0;
  for(const auto &[x,V]:H)for(X y:V){auto j=H.find(y);if(j==H.end())continue;
   for(X z:j->second)if(V.count(z)){
    ++tri;const auto &A=cache.at(x),&B=cache.at(y),&C=cache.at(z);std::array<W,7>L{};bool ok=true;
    for(unsigned i=0;i<7;i++){L[i]=members[A[i]^B[i]]&members[A[i]^C[i]];if(!L[i]){ok=false;break;}}
    if(ok){++yes;++k;print(q,{pt(x),pt(y),pt(z)},L);}
   }
  }
  if(k){++cls;max_tri=std::max(max_tri,k);}
 }
 // A truly exterior relaxed-zero class is supported in one leaf.
 std::map<std::array<U,3>,W>C;
 for(unsigned g=0;g<36;g++){
  std::map<U,std::vector<U>>M;
  for(unsigned x=1;x<16;x++)for(unsigned y=1;y<16;y++){U t=mat(x,y);auto h=res[g][t];if(h)M[h].push_back(x+16*y);}
  for(auto &[k,V]:M)for(unsigned x=0;x<V.size();x++)for(unsigned y=x+1;y<V.size();y++)for(unsigned z=y+1;z<V.size();z++){
   std::array<U,3>K{V[x],V[y],V[z]};std::sort(K.begin(),K.end());bool yes=true;
   for(unsigned i=0;i<3;i++)for(unsigned j=0;j<i;j++)if(!((K[i]^K[j])&15)||!((K[i]^K[j])>>4))yes=false;
   if(yes)C[K]|=W(1)<<g;
  }
 }
 auto kron=[](unsigned a,unsigned b){unsigned x=0;for(unsigned j=0;j<4;j++)if(b>>j&1)x|=a<<(4*j);return x;};
 for(unsigned e=0;e<7;e++)for(auto [K,g]:C){
   std::array<Pt,3>T;for(unsigned h=0;h<3;h++)T[h]={kron(F[e].a,K[h]&15),kron(F[e].b,K[h]>>4)};
   std::array<W,7>L;L.fill(members[0]);L[e]=g;++zero_counter;print(Q{},T,L);
 }
 std::cerr<<"rank2-triples "<<tri<<" feasible "<<yes<<" classes "<<cls<<" max "<<max_tri<<" zero "<<zero_counter<<" innerzero "<<C.size()<<'\n';
}
