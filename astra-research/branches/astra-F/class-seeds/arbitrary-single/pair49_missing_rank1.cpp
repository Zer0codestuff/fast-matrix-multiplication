#include <array>
#include <cstdint>
#include <vector>
#include <iostream>
using U=uint64_t;
struct M{std::array<U,4>a;};
static inline bool rank1(const M&x,const M&y,unsigned& aa,unsigned&bb){
 aa=0;bb=0;
 for(unsigned i=0;i<4;i++){
  U w=x.a[i]^y.a[i];
  for(unsigned j=0;j<4;j++){
   unsigned t=(w>>(16*j))&65535;
   if(!t)continue;
   if(bb && bb!=t)return false;
   bb=t;aa|=1u<<(4*i+j);
  }
 }
 return aa!=0;
}
int main(){
 unsigned n,m;
 if(!(std::cin>>n>>m))return 1;
 std::vector<M> W(n),X(m);
 for(auto&v:W)for(auto&x:v.a)std::cin>>x;
 for(auto&v:X)for(auto&x:v.a)std::cin>>x;
 uint64_t count=0;
 for(unsigned i=0;i<m;i++)for(auto&v:W){
  unsigned a,b;
  if(rank1(X[i],v,a,b)){std::cout<<i<<" "<<a<<" "<<b<<"\n";count++;}
 }
 std::cout<<"summary "<<n<<" "<<m<<" "<<count<<"\n";
}
