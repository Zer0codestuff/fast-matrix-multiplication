#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
struct D {uint64_t a,b;uint32_t x,y,u;bool operator<(const D& d)const{return a!=d.a?a<d.a:b<d.b;}};
int main(int argc,char**argv){
 int n=std::stoi(argv[1]);assert(n<=5);unsigned N=1u<<(2*n);
 std::vector<D> all;all.reserve((N-1)*(N-1));
 for(unsigned a=1;a<N;++a)for(unsigned b=1;b<N;++b){
  uint64_t out[2]{};uint32_t in=0;
  for(unsigned i=0;i<2*n;++i)if(a>>i&1){
   for(unsigned j=0;j<2*n;++j)if(b>>j&1){
    unsigned k=i*(2*n)+j,m=i/2,l=i%2;
    if(j==i)in^=1u<<(2*m+l);
    else if(j==2*((m+1)%n)+l)in^=1u<<(2*n+2*m+l);
    else out[k/64]^=1ull<<(k%64);
   }
  }
  all.push_back({out[0],out[1],a,b,in});
 }
 std::sort(all.begin(),all.end());unsigned mx=0;uint64_t buckets[1024]{}, touch[32]{};std::vector<D> big;
 for(unsigned i=0,j;i<all.size();i=j){
  for(j=i+1;j<all.size()&&all[i].a==all[j].a&&all[i].b==all[j].b;++j){}
  if(!all[i].a&&!all[i].b)continue;
  unsigned len=j-i;assert(len<1024);++buckets[len];
  if(len>mx)mx=len;
  uint32_t m=0;for(unsigned k=i;k<j;++k)m|=all[i].u^all[k].u;
  unsigned e=0;for(int z=0;z<2*n;++z)if((m>>(2*z))&3)++e;
  ++touch[e];
  if(len>=3)for(unsigned k=i;k<j;++k)big.push_back(all[k]);
 }
 std::cout<<"n="<<n<<" terms="<<all.size()<<" raySizeMax="<<mx<<" hist:";
 for(unsigned i=1;i<=mx;++i)std::cout<<" "<<i<<":"<<buckets[i];
 std::cout<<"\n";
 std::cout<<"touch histogram";for(int i=0;i<2*n+1;++i)if(touch[i])std::cout<<" "<<i<<":"<<touch[i];std::cout<<"\n";
 for(auto d:big)std::cout<<d.a<<","<<d.b<<","<<d.x<<","<<d.y<<","<<d.u<<"\n";
}
