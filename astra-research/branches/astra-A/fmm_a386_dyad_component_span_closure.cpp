#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <cassert>
using U=uint64_t;
using A=std::array<U,63>;
#define OUT std::cout
static unsigned rows, cols;
static void rankone(const A& a,const A& b,std::set<std::pair<U,U>>&S) {
 U p=0,m=0;
 for(unsigned i=0;i<rows;i++) {const U x=a[i]^b[i];if (x) {if (p&&p!=x) return;p=x;m|=U(1)<<i;}}
 if (m)S.emplace(m,p);
}
int main(int argc,char**argv){
 bool other=argc>1;
 unsigned n;std::cin>>rows>>cols>>n;assert(rows<=63&&cols<=63);
 std::vector<std::vector<A>>F(n);
 for(auto& K:F){unsigned k;std::cin>>k;assert(k<=20);std::vector<A>B(k);for(auto&a:B)for(unsigned j=0;j<rows;j++)std::cin>>a[j];
  A x{};for(unsigned i=1;i<(1u<<k);i++){const auto&a=B[__builtin_ctz(i)];for(unsigned j=0;j<rows;j++)x[j]^=a[j];K.push_back(x);}
 }
 std::set<std::pair<U,U>>Q,S;A z{};U tested=0;
 for(auto& K:F)for(auto& x:K)rankone(x,z,Q);
 for(unsigned k=0;k<n;k++)for(unsigned j=0;j<k;j++){
  const auto& X=F[k];const auto&Y=F[j];tested+=U(X.size())*Y.size();
  if(other){for(auto&a:Y)for(auto&b:X)rankone(a,b,S);}
  else{for(auto&a:X)for(auto&b:Y)rankone(a,b,S);}
 }
 OUT<<tested<<' '<<Q.size()<<' '<<S.size()<<'\n';
 for(auto p:Q)OUT<<p.first<<' '<<p.second<<'\n';for(auto p:S)OUT<<p.first<<' '<<p.second<<'\n';
}
