#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <cstdint>
using U=uint64_t;
struct X{int id;std::array<U,3>v;};
int main(){
 int n;std::cin>>n;assert(n==299);std::vector<X>T(n);
 for(auto &t:T)std::cin>>t.id>>t.v[0]>>t.v[1]>>t.v[2];
 std::vector<std::array<int,3>>un;
 long cnt=0;
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k){
  ++cnt;int dep=0;
  for(int q=0;q<3;++q){
   U a=T[i].v[q],b=T[j].v[q],c=T[k].v[q];
   dep+=(a==0||b==0||c==0||a==b||a==c||b==c||(a^b^c)==0);
  }
  bool stop=dep<2;
  if(!stop)un.push_back({T[i].id,T[j].id,T[k].id});
 }
 std::cout<<"all "<<cnt<<" triples, twice rank-deficient seeds "<<un.size()<<"\n";
 for(auto a:un)std::cout<<a[0]<<' '<<a[1]<<' '<<a[2]<<"\n";
 assert(cnt==4410549);
}
