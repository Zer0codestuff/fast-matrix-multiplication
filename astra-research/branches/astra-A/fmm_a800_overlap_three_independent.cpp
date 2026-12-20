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
  ++cnt;std::array<int,3>I{i,j,k};bool stop=false;
  for(int z=0;z<3;++z){
   int r=0;
   for(int q=0;q<3;++q){
    U a=T[I[z]].v[q],b=T[I[(z+1)%3]].v[q],c=T[I[(z+2)%3]].v[q];
    r+=(a!=0&&a!=b&&a!=c&&a!=(b^c));
   }
   if(r>=2){stop=true;break;}
  }
  if(!stop)un.push_back({T[i].id,T[j].id,T[k].id});
 }
 std::cout<<"all "<<cnt<<" triples, unpeelable "<<un.size()<<"\n";
 for(auto a:un)std::cout<<a[0]<<' '<<a[1]<<' '<<a[2]<<"\n";
 assert(cnt==4410549&&un.size()==4);
}
