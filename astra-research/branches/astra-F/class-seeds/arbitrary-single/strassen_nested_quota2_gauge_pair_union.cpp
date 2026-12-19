// Enumerate every rank-two pair difference admitted by some independently gauged inner binary Strassen leaves.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using U=uint16_t;using W=uint64_t;using Q=std::array<W,3>;
struct Hash {size_t operator()(Q x)const{W a=x[0]^(x[1]*0xa0761d6478bd642fULL)^(x[2]*0xe7037ed1a0b428dbULL);a^=a>>29;return (a*0x2127599bf4325c37ULL)^(a>>47);}};
struct Point{U a=0,b=0;};
std::array<U,7>A,B;std::array<W,65536>members{};
std::array<int,65536>Index;std::array<U,65536>reduced{};
std::array<std::array<int,256>,256>D;std::array<std::array<U,16>,16>Miss;
using BitSet=std::array<W,4>;std::array<BitSet,256>Adj{};
std::unordered_set<Q,Hash> keys;std::array<W,8>rows{};W good=0,bases=0,zero=0;
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
bool indep(const std::vector<unsigned>&L){bool a=false,b=false,c=false;for(auto u:L){a|=bool(u&15);b|=bool(u>>4);c|=(u&15)!=(u>>4);}return a&&b&&c;}
struct Span{std::array<unsigned,16>p{};unsigned r=0;bool add(unsigned x){while(x){const unsigned j=31-__builtin_clz(x);if(!p[j]){p[j]=x;++r;return true;}x^=p[j];}return false;}};
Q quotient(U a,U b){
 Q x{};for(unsigned r=0;r<4;r++)for(unsigned s=0;s<4;s++){
   const W q=Miss[(a>>(4*r))&15][(b>>(4*s))&15];const unsigned h=9*(4*r+s),i=h>>6,r=h&63;
   x[i]|=q<<r;if(r>55)x[i+1]|=q>>(64-r);
 }
 return x;
}
void process(const std::vector<unsigned>&L){
 if(!indep(L))return;
 BitSet Z;Z.fill(~W(0));for(unsigned x:L)for(unsigned j=0;j<4;j++)Z[j]&=Adj[x][j];
 std::vector<unsigned>B0;for(unsigned j=0;j<4;j++)for(W q=Z[j];q;q&=q-1)B0.push_back(64*j+__builtin_ctzll(q));
 if(!indep(B0))return;
 std::vector<unsigned>A0{0};for(unsigned x:L){auto K=A0;for(unsigned u:K)A0.push_back(u^x);}
 std::array<unsigned,4>X,Y;
 using Quad=std::array<unsigned,4>;
 std::vector<std::pair<Quad,std::pair<U,U>>> AA,BB;
 auto maps=[&](const std::vector<unsigned>&Z,std::vector<std::pair<Quad,std::pair<U,U>>>&T,unsigned r){
  for(unsigned a:Z)for(unsigned b:Z)for(unsigned c:Z)for(unsigned d:Z){
   Quad P={a,b,c,d};Span G;U x=0,y=0;
   for(unsigned j=0;j<4;j++){G.add(P[j]);x|=(P[j]&15)<<(4*j);y|=(P[j]>>4)<<(4*j);}
   if(G.r<r||!x||!y||x==y)continue;
   T.emplace_back(P,std::make_pair(x,y));
  }
 };
 maps(A0,AA,L.size());maps(B0,BB,0);
 for(const auto &[u,p]:AA)for(const auto &[v,q]:BB){
   if(p>std::make_pair(p.second,p.first))continue; // choose increasing first exterior left mask
   ++bases;
   std::array<U,7> X{};for(unsigned a=0;a<4;a++)for(unsigned b=0;b<4;b++){
    const int z=D[u[a]][v[b]];if(z<0)std::abort();
    for(unsigned i=0;i<7;i++)if(z>>i&1)X[i]|=1<<(4*a+b);
   }
   bool ok=true;unsigned t=0;for(U x:X){if(!members[x])ok=false;t+=x!=0;}if(!ok)continue;
   ++good;++rows[t];
   const auto q0=quotient(p.first,q.first);keys.insert(q0);if(q0==Q{})++zero;
   if(std::cin.good()&&std::cout.good())std::cout<<p.first<<' '<<q.first<<' '<<p.second<<' '<<q.second<<' '<<q0[0]<<' '<<q0[1]<<' '<<q0[2]<<'\n';
 }
}
void pivots(unsigned k,unsigned at,std::vector<unsigned>&p){
 if(!k){std::vector<std::vector<unsigned>>H;for(unsigned t:p){unsigned L=(1<<t)-1;for(unsigned s:p)L&=~(1<<s);std::vector<unsigned>R;unsigned x=L;for(;;){R.push_back((1<<t)|x);if(!x)break;x=(x-1)&L;}H.push_back(R);}
  std::vector<unsigned>u;auto rec=[&](auto &self,unsigned j)->void{if(j==H.size()){process(u);return;}for(auto x:H[j]){u.push_back(x);self(self,j+1);u.pop_back();}};rec(rec,0);return;
 }
 for(unsigned j=at;j+k<=8;j++){p.push_back(j);pivots(k-1,j+1,p);p.pop_back();}
}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 for(unsigned i=0;i<7;i++)std::cin>>A[i]>>B[i];
 unsigned n;std::cin>>n;if(n!=36)return 1;
 for(unsigned u=0;u<n;u++){
   std::array<U,7>X;for(U&t:X)std::cin>>t;
   for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=X[j];members[x]|=W(1)<<u;}
 }
 Index.fill(-1);U P[16]={};
 for(unsigned i=0;i<7;i++){
  U x=mat(A[i],B[i]);while(x){unsigned q=31-__builtin_clz(x);if(!P[q]){P[q]=x;break;}x^=P[q];}if(!x)return 2;
 }
 for(unsigned s=0;s<128;s++){U x=0;for(unsigned j=0;j<7;j++)if(s>>j&1)x^=mat(A[j],B[j]);Index[x]=s;}
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  U x=mat(a,b),y=0;unsigned q=0;
  for(int j=15;j>=0;j--)if(P[j]&&(x>>j&1))x^=P[j];
  for(unsigned j=0;j<16;j++)if(!P[j]){y|=((x>>j)&1)<<q;++q;}
  if(q!=9)return 3;Miss[a][b]=y;
 }
 for(unsigned a=0;a<256;a++)for(unsigned b=0;b<256;b++){
  const int x=Index[mat(a&15,b&15)^mat(a>>4,b>>4)];D[a][b]=x;if(x>=0)Adj[a][b/64]|=W(1)<<(b%64);
 }
 keys.reserve(100000);std::vector<unsigned>L;for(unsigned k=1;k<=3;k++)pivots(k,0,L);
 std::cerr<<"rank2 considered "<<bases<<" admitted "<<good<<" quotient classes "<<keys.size()<<" zero "<<zero<<" support";
 for(unsigned j=0;j<8;j++)if(rows[j])std::cerr<<' '<<j<<':'<<rows[j];std::cerr<<'\n';
}
