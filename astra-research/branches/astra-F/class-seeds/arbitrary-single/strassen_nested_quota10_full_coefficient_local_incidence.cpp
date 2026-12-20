// Fast exact local covariance profiles for full coefficient rank 6 or 7
// at ten exterior dyads. Atlas rank-two skyline is derived independently.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<U,16>A{},T{};unsigned r=0;
 bool add(U x,U y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<U,U> get(U x)const{U y=0;for(int z=15;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
U mat(unsigned a,unsigned b){U m=0;for(auto u=a;u;u&=u-1)m|=b<<(4*__builtin_ctz(u));return m;}
unsigned rank(U M){Lin H;for(unsigned i=0;i<4;i++)H.add(M>>(4*i)&15);return H.r;}
struct R{unsigned a,b,c;};
using L7=std::array<U,7>;
using R7=std::array<unsigned,7>;
constexpr std::array<unsigned,7> pow5{1,5,25,125,625,3125,15625};
std::array<std::array<unsigned,16>,16>D;
std::array<unsigned,65536> mrank;
L7 dec(unsigned a,unsigned b){
 L7 V{};
 for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)for(unsigned k=D[(a>>(4*i))&15][(b>>(4*j))&15];k;k&=k-1)V[__builtin_ctz(k)]|=1<<(4*i+j);
 return V;
}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=4)return 1;
 unsigned d=std::stoul(argv[3]);if(d!=6&&d!=7)return 2;
 std::array<R,7>F;for(auto &u:F)std::cin>>u.a>>u.b>>u.c;
 Lin O;for(unsigned i=0;i<7;i++)assert(O.add(mat(F[i].a,F[i].b),1u<<i));
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++)D[a][b]=O.get(mat(a,b)).second;
 unsigned n;std::cin>>n;assert(n==36);
 std::array<std::array<R,7>,36>G;for(auto &g:G)for(auto &u:g)std::cin>>u.a>>u.b>>u.c;
 for(unsigned A=0;A<65536;A++)mrank[A]=rank(A);
 static std::array<std::array<unsigned char,128>,65536>L;
 for(auto &u:L)u.fill(5);
 for(const auto &g:G){
  std::array<U,128> F{},V{};
  for(unsigned i=1;i<128;i++){auto j=__builtin_ctz(i);F[i]=F[i&(i-1)]|(1u<<g[j].c);V[i]=V[i&(i-1)]^mat(g[j].a,g[j].b);}
  for(unsigned f=0;f<128;f++){
   unsigned q=__builtin_popcount(f);std::array<unsigned,128>Z{};
   for(unsigned u=0;u<128;u++){unsigned h=0;for(unsigned v=f;v;v&=v-1){const auto j=__builtin_ctz(v);h|=(u>>j&1)<<__builtin_popcount(f&((1u<<j)-1));}Z[u]=h;}
   for(unsigned u=0;u<128;u++)L[F[f]][Z[u]]=std::min<unsigned>(L[F[f]][Z[u]],mrank[V[u]]);
  }
 }
 std::set<R7> P2;unsigned a,b,c,e;W x,y,z;
 std::ifstream A(argv[1]);W rects=0;
 while(A>>a>>b>>c>>e>>x>>y>>z){
  auto u=dec(a,b),v=dec(c,e);R7 R{};for(unsigned i=0;i<7;i++)R[i]=mrank[u[i]^v[i]];
  P2.insert(R);++rects;
 }
 assert(rects==701487);
 std::array<std::set<R7>,3>P;P[0]=P2;
 unsigned n3,n4;std::cin>>n3>>n4;
 for(unsigned i=0;i<n3;i++){R7 R;for(auto &a:R)std::cin>>a;P[1].insert(R);}
 for(unsigned i=0;i<n4;i++){R7 R;for(auto &a:R)std::cin>>a;P[2].insert(R);}
 std::array<std::array<unsigned char,78125>,3> AL{};
 for(unsigned r=0;r<3;r++)for(const auto &R:P[r]){
  auto go=[&](auto &self,unsigned e,unsigned p)->void{
   if(e==7){AL[r][p]=1;return;}
   for(unsigned i=0;i<=R[e];i++)self(self,e+1,p+pow5[e]*i);
  };go(go,0,0);
 }
 std::ifstream I(argv[2]);unsigned id=0,w;L7 f{};std::array<W,8>hist{},numhist{},hit{};
 while(I>>f[0]>>f[1]>>f[2]>>f[3]>>f[4]>>f[5]>>f[6]>>w){
  Lin B;std::array<std::vector<unsigned>,7>C;
  for(unsigned j=0;j<7;j++)for(unsigned m=f[j];m;m&=m-1){const U u=mat(F[j].c,__builtin_ctz(m));B.add(u,1u<<B.r);C[j].push_back(u);}
  assert(B.r==d);
  for(auto &Z:C)for(unsigned &u:Z){auto [r,v]=B.get(u);assert(!r);u=v;}
  std::array<std::array<unsigned,128>,7>sig{};
  for(unsigned j=0;j<7;j++){
   assert(L[f[j]][0]==0);
   for(unsigned v=1;v<(1u<<d);v++){
    unsigned p=0;for(unsigned u=0;u<C[j].size();u++)p|=(__builtin_popcount(v&C[j][u])&1)<<u;
    assert(L[f[j]][p]<5);sig[j][v]=pow5[j]*L[f[j]][p];
   }
  }
  std::array<std::array<W,2>,3> M{};
  Lin H;
  for(unsigned v=1;v<(1u<<d);v++){
   unsigned r=0;for(unsigned j=0;j<7;j++)r+=sig[j][v];
   for(unsigned k=0;k<3;k++)if(AL[k][r])M[k][v>>6]|=W(1)<<(v&63);
   if(AL[0][r])H.add(v);
  }
  hist[H.r]+=w;++numhist[H.r];
  if(d==7&&H.r<3){++id;continue;}
  std::cout<<id++<<' '<<w<<' '<<H.r;for(auto m:M)std::cout<<' '<<m[0]<<' '<<m[1];std::cout<<'\n';
 }
 std::cerr<<"rank2 exact atlas triples "<<rects<<" unique rank vectors "<<P2.size()<<" geometries "<<id<<" rank histogram";
 for(unsigned i=0;i<=d;i++)std::cerr<<' '<<i<<':'<<numhist[i]<<'/'<<hist[i];
 std::cerr<<'\n';
}
