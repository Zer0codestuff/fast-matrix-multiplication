#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <utility>
using E=unsigned __int128;
using V=std::vector<std::pair<std::size_t,E>>;
struct Term{E w;V a,b;};
bool wide(E& a){
 std::uint64_t lo,hi;
 if(!(std::cin>>lo>>hi))return false;
 a=E(lo)+(E(hi)<<64);return true;
}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 std::size_t m,n,p,R; E d;
 if(!(std::cin>>m>>n>>p>>R)||!wide(d)||!m||!n||!p||m>1024||n>1024||p>1024||n*m*n*p>33554432) return 2;
 std::vector<std::vector<std::pair<std::size_t,E>>> cuts(m*n);
 std::vector<Term> rows(R);
 auto parse=[](V& row,std::size_t max){
    std::size_t l;if(!(std::cin>>l) || l>max) return false;
    row.resize(l);
    for(auto& q:row) if(!(std::cin>>q.first)||!wide(q.second)||q.first>=max)return false;
    return true;
 };
 for(std::size_t r=0;r<R;r++){
    V a; auto& t=rows[r];
    if(!wide(t.w)||!parse(a,m*n)||!parse(t.a,n*p)||!parse(t.b,p*m))return 2;
    for(auto [i,z]:a) cuts[i].push_back({r,z*t.w});
 }
 std::string extra;if(std::cin>>extra)return 2;
 std::vector<E> D(n*p*p*m);
 std::size_t misses=0;
 for(std::size_t h=0;h<m*n;h++){
   std::fill(D.begin(),D.end(),0);
   auto i=h/n,j=h%n;
   for(std::size_t k=0;k<p;k++)D[(j*p+k)*p*m+k*m+i]=0-d;
   for(auto [s,w]:cuts[h]){
     const auto& t=rows[s];
     for(auto [x,a]:t.a){
       auto* ds=D.data()+x*p*m;auto wa=w*a;
       for(auto [y,b]:t.b)ds[y]+=wa*b;
     }
   }
   for(auto q:D) misses+=bool(q);
 }
 std::cout<<misses<<'\n';
}
