#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;
using Ranks=std::array<unsigned,7>;
struct Lin{
 std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
 std::vector<unsigned> kernel() const{
  std::vector<unsigned> a;
  for(unsigned j=0;j<16;j++)if(!A[j]){
   unsigned x=1<<j;
   for(unsigned k=0;k<16;k++)if(__builtin_popcount(A[k]&x)&1)x^=1<<k;
   for(unsigned k=0;k<16;k++)assert(!(__builtin_popcount(A[k]&x)&1));
   a.push_back(x);
  }
  return a;
 }
};
U dy(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
U mul(U a,U b){
 U z=0;
 for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)if(a>>(4*i+j)&1)z^=((b>>(4*j))&15)<<(4*i);
 return z;
}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 Lin W0;std::array<U,7>B;
 for(unsigned e=0;e<7;e++){unsigned a,b,c;std::cin>>a>>b>>c;B[e]=dy(a,b);assert(W0.add(B[e],1<<e));}
 std::array<U,128> R{};
 for(unsigned a=1;a<128;a++)R[a]=R[a&(a-1)]^B[__builtin_ctz(a)];
 std::array<std::vector<unsigned>,128>E;
 for(unsigned r=0;r<128;r++){
  std::array<unsigned,16>M{};
  for(unsigned i=0;i<16;i++){
   auto [u,v]=W0.get(mul(1<<i,R[r]));
   for(unsigned z=u;z;z&=z-1)M[__builtin_ctz(z)]|=1<<i;
  }
  for(unsigned m:M)if(m)E[r].push_back(m);
 }
 std::array<unsigned,5>all{},feasible{};
 unsigned hist[5][17]{};
 std::set<Ranks> unique;
 const std::array<std::array<unsigned,3>,3>L{{{0,1,5},{0,2,3},{0,4,6}}};
 std::array<std::set<unsigned>,3> line;
 auto addP=[&](std::array<std::array<Lin,7>,3>& LR){
  for(unsigned m=0;m<3;m++){
   unsigned p=0;for(int u=6;u>=0;u--){assert(LR[m][u].r<=4);p=p*5+LR[m][u].r;}
   line[m].insert(p);
  }
 };
 std::vector<unsigned> J;
 auto inspect=[&](){
  Lin col;Lin E0;
  for(unsigned s:J){
   for(unsigned j=0;j<4;j++){
    unsigned p=0;for(unsigned i=0;i<4;i++)p|=((R[s]>>(4*i+j))&1)<<i;
    col.add(p);
   }
   for(unsigned u:E[s])E0.add(u);
  }
  const unsigned dim=J.size();all[dim]++;
  if(col.r!=4)return;
  feasible[dim]++;auto K=E0.kernel();
  assert(K.size()>0);
  for(unsigned m:E0.A)assert(!(__builtin_popcount(m&0x8421)&1));
  hist[dim][K.size()]++;
  std::array<Lin,7> rk;std::array<std::array<Lin,7>,3> LR;
  for(unsigned u:K){
   std::array<unsigned,7> z{};
   for(unsigned j=0;j<J.size();j++){
    auto [a,b]=W0.get(mul(u,R[J[j]]));assert(!a);
    for(unsigned t=b;t;t&=t-1)z[__builtin_ctz(t)]|=1<<j;
   }
   for(unsigned e=0;e<7;e++)rk[e].add(z[e]);
   for(unsigned m=0;m<3;m++)for(unsigned u=1;u<8;u++){
    unsigned p=0;for(unsigned i=0;i<3;i++)if(u>>i&1)p^=z[L[m][i]];
    LR[m][u-1].add(p);
   }
  }
  Ranks p{};for(unsigned e=0;e<7;e++)p[e]=rk[e].r;
  unique.insert(p);addP(LR);
 };
 // RREF enumeration with highest set pivot; assign all lower nonpivot entries.
 for(unsigned piv=1;piv<128;piv++){
  const unsigned k=__builtin_popcount(piv);if(k>4)continue;
  std::vector<unsigned>P;
  for(unsigned u=piv;u;u&=u-1)P.push_back(__builtin_ctz(u));
  auto dfs=[&](auto &self,unsigned d)->void{
   if(d==k){inspect();return;}
   const unsigned p=P[d],rem=((1u<<p)-1)&~piv;
   for(unsigned w=rem;;w=(w-1)&rem){J.push_back(w|(1u<<p));self(self,d+1);J.pop_back();if(!w)break;}
  };dfs(dfs,0);
 }
 for(unsigned i=1;i<=4;i++){
  std::cerr<<"right dim "<<i<<" all "<<all[i]<<" rank4 compatible "<<feasible[i];
  for(unsigned j=0;j<17;j++)if(hist[i][j])std::cerr<<" K"<<j<<':'<<hist[i][j];
  std::cerr<<'\n';
 }
 assert(all[1]==127&&all[2]==2667&&all[3]==11811&&all[4]==11811);
 unsigned n=0;
 for(const auto &p:unique){
  bool maximal=true;
  for(const auto &q:unique)if(p!=q){
   bool yes=true;for(unsigned j=0;j<7;j++)yes&=p[j]<=q[j];if(yes){maximal=false;break;}
  }
  if(maximal){n++;std::cout<<"profile";for(auto a:p)std::cout<<' '<<a;std::cout<<'\n';}
 }
 std::cerr<<"distinct rank profiles "<<unique.size()<<" maximal "<<n<<'\n';
 for(unsigned m=0;m<3;m++)for(unsigned a:line[m])std::cout<<"line "<<m<<' '<<a<<'\n';
}
