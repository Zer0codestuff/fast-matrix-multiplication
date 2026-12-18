#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <utility>
using V=std::vector<std::pair<std::size_t,std::uint64_t>>;
struct Term{std::uint64_t w;V a,b;};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 std::size_t m,n,p,R;std::uint64_t d;
 if(!(std::cin>>m>>n>>p>>R>>d)||!m||!n||!p||m>1024||n>1024||p>1024||n*m*n*p>33554432) return 2;
 std::vector<std::vector<std::pair<std::size_t,std::uint64_t>>> cuts(p*m);
 std::vector<Term> rows(R);
 auto parse=[](V& row,std::size_t max){
    std::size_t l;if(!(std::cin>>l) || l>max) return false;
    row.resize(l);
    for(auto& q:row) if(!(std::cin>>q.first>>q.second)||q.first>=max)return false;
    return true;
 };
 for(std::size_t r=0;r<R;r++){
    auto& t=rows[r];V c;
    if(!(std::cin>>t.w)||!parse(t.a,m*n)||!parse(t.b,n*p)||!parse(c,p*m))return 2;
    for(auto [i,z]:c) cuts[i].push_back({r,z*t.w});
 }
 std::string extra;if(std::cin>>extra)return 2;
 std::vector<std::uint64_t> D(m*n*n*p);
 std::size_t misses=0;
 for(std::size_t h=0;h<p*m;h++){
   std::fill(D.begin(),D.end(),0);
   auto k=h/m,i=h%m;
   for(std::size_t j=0;j<n;j++)D[(i*n+j)*n*p+j*p+k]=0-d;
   for(auto [s,w]:cuts[h]){
     const auto& t=rows[s];
     for(auto [x,a]:t.a){
       auto* ds=D.data()+x*n*p;auto wa=w*a;
       for(auto [y,b]:t.b)ds[y]+=wa*b;
     }
   }
   for(auto q:D) misses+=bool(q);
 }
 std::cout<<misses<<'\n';
}
