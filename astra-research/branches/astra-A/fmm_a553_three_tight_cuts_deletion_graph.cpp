#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using U=uint32_t;using U64=uint64_t;
struct Cut{std::unordered_set<U64>M;std::vector<std::array<U,8>>A;};
U64 pack(const std::array<U,10>&x){U64 p=0;for(int i=9;i>=0;i--)p=(p<<6)|x[i];return p;}
constexpr U64 mask(int i){return (1ull<<(6*i))-1;}
U64 del(U64 p,int i,int j){return (p&mask(i))|((p>>6)&(mask(j-1)^mask(i)))|((p>>12)&~mask(j-1));}
struct Test {bool original=false,biclique=false;};
Test check(const Cut&C,U64 p){
 std::array<U,10>N{};bool ok=false;
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)if(C.M.count(del(p,i,j))){
  ok=true;N[i]|=1u<<j;N[j]|=1u<<i;
 }
 if(!ok)return{};
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)if(__builtin_popcount(N[i]&N[j])>=2)return{true,true};
 return{true,false};
}
int main(int argc,char**argv){
 assert(argc==3);std::ifstream in(argv[1]);std::ofstream out(argv[2]);std::array<Cut,3>C;
 for(auto &c:C){
  unsigned n;in>>n;assert(n==6933);while(n--){
   std::array<U,8>a;U64 p=0;for(auto &x:a)in>>x;
   for(int i=7;i>=0;i--)p=(p<<6)|a[i];
   c.A.push_back(a);assert(c.M.insert(p).second);
  }
 }
 std::array<uint64_t,3> passedOpt{},passedGraph{};uint64_t tested=0;
 std::unordered_set<U64> Seen,Alive;
 for(auto &a:C[0].A)for(U x=1;x<64;x++)for(U y=x;y<64;y++){
  std::array<U,10>b;std::copy(a.begin(),a.end(),b.begin());b[8]=x;b[9]=y;std::sort(b.begin(),b.end());U64 p=pack(b);
  // Require C0's displayed 8 factors be the lexicographically least retained C0 multiset.
  // Removing smaller slots increases the sorted kept list lexicographically, but packed
  // numbers compare from the large end; any total order suffices here.
  U64 h=0;for(int k=7;k>=0;k--)h=(h<<6)|a[k];
  bool canonical=true;
  for(int i=0;i<10&&canonical;i++)for(int j=i+1;j<10;j++){
   U64 d=del(p,i,j);if(d<h&&C[0].M.count(d)){canonical=false;break;}
  }
  if(!canonical)continue;
  // Same retained multiset and same complement uniquely determined by the parent multiset.
  ++tested;auto s0=check(C[0],p);assert(s0.original);++passedOpt[0];if(!s0.biclique)continue;++passedGraph[0];
  auto s1=check(C[1],p);if(!s1.original)continue;++passedOpt[1];if(!s1.biclique)continue;++passedGraph[1];
  auto s2=check(C[2],p);if(!s2.original)continue;++passedOpt[2];if(!s2.biclique)continue;++passedGraph[2];
  assert(Alive.insert(p).second);for(U q:b)out<<q<<" ";out<<"\n";
 }
 std::cout<<"tested "<<tested<<"\n";
 for(int i=0;i<3;i++)std::cout<<"cut "<<i<<" nonempty "<<passedOpt[i]<<" biclique "<<passedGraph[i]<<"\n";
}
