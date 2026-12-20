// Extend each exact eleven-slot rank-r orbit to all twelve/thirteen-slot
// native footprints that have the minimum distance forced by F109.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
#include <cstdint>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<U,16>A{},T{};unsigned r=0;
 bool add(U x,U y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<U,U> get(U x)const{U y=0;for(int z=15;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
U mat(unsigned a,unsigned b){U m=0;for(auto u=a;u;u&=u-1)m|=b<<(4*__builtin_ctz(u));return m;}
using L7=std::array<U,7>;
struct Tri{unsigned i,j,k,m;};
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3&&argc!=4)return 1;const unsigned emit=argc==4?std::stoul(argv[3]):0;assert(emit==0||emit==14||emit==15);
 unsigned d=std::stoul(argv[2]);if(d!=6&&d!=7)return 2;
 std::array<unsigned,7>C;for(auto &u:C){unsigned a,b;std::cin>>a>>b>>u;}
 unsigned n;std::cin>>n;assert(n==36);std::array<bool,65536> local{};
 for(unsigned g=0;g<n;g++){
  std::array<unsigned,7> V;for(auto &u:V){unsigned a,b;std::cin>>a>>b>>u;}
  for(unsigned s=0;s<128;s++){U x=0;for(auto q=s;q;q&=q-1)x|=1u<<V[__builtin_ctz(q)];local[x]=true;}
 }
 std::vector<Tri>R;
 for(unsigned i=0;i<7;i++)for(unsigned j=i+1;j<7;j++)for(unsigned k=j+1;k<7;k++)if(!(C[i]^C[j]^C[k]))for(unsigned a=1;a<16;a++)for(unsigned b=a+1;b<16;b++)if((a^b)>b)R.push_back({i,j,k,(1u<<a)|(1u<<b)|(1u<<(a^b))});
 assert(R.size()==105);
 auto rectangle=[&](const L7&f,unsigned bound){for(auto [i,j,k,m]:R)if(__builtin_popcount(f[i]&m)+__builtin_popcount(f[j]&m)+__builtin_popcount(f[k]&m)>=bound)return true;return false;};
 struct P{unsigned e,k,v;};
 std::ifstream I(argv[1]);unsigned w,id=0;L7 f{};W total=0;
 std::array<W,5>cells{},weight{},ext{};
 while(I>>f[0]>>f[1]>>f[2]>>f[3]>>f[4]>>f[5]>>f[6]>>w){
  Lin B;std::vector<U>V;
  for(unsigned j=0;j<7;j++)for(unsigned m=f[j];m;m&=m-1){const U u=mat(C[j],__builtin_ctz(m));B.add(u,1u<<B.r);V.push_back(u);}
  assert(B.r==d&&V.size()==13);
  for(unsigned j=0;j<V.size();j++)V[j]=B.get(V[j]).second;
  std::array<unsigned,128>D{};std::vector<unsigned> low;
  for(unsigned v=1;v<(1u<<d);v++){
   for(unsigned u:V)D[v]+=__builtin_popcount(u&v)&1;
   assert(D[v]>=4);
   if(D[v]==4)low.push_back(v);
  }
  std::vector<P>T;
  for(unsigned e=0;e<7;e++)for(unsigned j=1;j<16;j++)if(!(f[e]>>j&1)&&local[f[e]|(1u<<j)]){
   auto [u,v]=B.get(mat(C[e],j));if(u)continue;
   T.push_back({e,j,v});
  }
  unsigned t12=0,t13=0;
  for(const P&p:T){
   bool ok=true;for(unsigned v:low)if(!(__builtin_popcount(v&p.v)&1)){ok=false;break;}if(!ok)continue;
   f[p.e]|=1u<<p.k;if(rectangle(f,d==7?8:9)){f[p.e]^=1u<<p.k;continue;}
   ++t12;if(emit==14){for(U u:f)std::cout<<u<<' ';std::cout<<'\n';}
   std::vector<unsigned> low2;
   for(unsigned v=1;v<(1u<<d);v++)if(D[v]+(__builtin_popcount(v&p.v)&1)==5)low2.push_back(v);
   for(const P&q:T){
    if(std::pair{q.e,q.k}<=std::pair{p.e,p.k}||!local[f[q.e]|(1u<<q.k)])continue;
    bool ok=true;for(unsigned v:low2)if(!(__builtin_popcount(v&q.v)&1)){ok=false;break;}if(!ok)continue;
    f[q.e]|=1u<<q.k;if(!rectangle(f,d==7?8:9)){++t13;if(emit==15){for(U u:f)std::cout<<u<<' ';std::cout<<'\n';}}f[q.e]^=1u<<q.k;
   }
   f[p.e]^=1u<<p.k;
  }
  total+=w;
  if(t12){++cells[2];weight[2]+=w;ext[2]+=W(w)*t12;}
  if(t13){++cells[3];weight[3]+=w;ext[3]+=W(w)*t13;}
  if((t12||t13)&&!emit){std::cout<<id<<' '<<w<<' '<<t12<<' '<<t13;for(U u:f)std::cout<<' '<<u;std::cout<<'\n';}
  ++id;
 }
 std::cerr<<"old "<<id<<'/'<<total<<" fourteen candidates "<<cells[2]<<'/'<<weight[2]<<" pair-extension incidences "<<ext[2]<<" fifteen candidates "<<cells[3]<<'/'<<weight[3]<<" trio extension incidences "<<ext[3]<<'\n';
}
