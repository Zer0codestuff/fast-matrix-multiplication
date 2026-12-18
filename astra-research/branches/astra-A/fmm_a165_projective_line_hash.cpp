#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdint>
using Z=uint64_t;
struct E{Z h;uint16_t a,b;};
std::vector<int> inv;
int norm(int64_t a,int p){a%=p;if(a<0)a+=p;return int(a);}
int main(){
   int n,p;std::cin>>n>>p;if(n>65000||p>65537)return 2;
   std::vector<std::array<int,3>>V(n);for(auto&u:V)std::cin>>u[0]>>u[1]>>u[2];
   inv.resize(p);inv[1]=1;for(int a=2;a<p;a++)inv[a]=norm(-int64_t(p/a)*inv[p%a],p);
   std::vector<E> R;R.reserve(size_t(n)*(n-1)/2);
   for(int i=0;i<n;i++)for(int j=0;j<i;j++){
       auto a=V[i],b=V[j];
       int x=norm(int64_t(a[1])*b[2]-int64_t(a[2])*b[1],p);
       int y=norm(int64_t(a[2])*b[0]-int64_t(a[0])*b[2],p);
       int z=norm(int64_t(a[0])*b[1]-int64_t(a[1])*b[0],p);
       int q=x?x:y?y:z;if(!q)return 3;
       int t=inv[q];x=norm(int64_t(x)*t,p);y=norm(int64_t(y)*t,p);z=norm(int64_t(z)*t,p);
       R.push_back({Z(x)|(Z(y)<<17)|(Z(z)<<34),uint16_t(j),uint16_t(i)});
   }
   std::sort(R.begin(),R.end(),[](auto u,auto v){return u.h<v.h;});
   for(size_t i=0;i<R.size();){
       size_t j=i+1;while(j<R.size()&&R[j].h==R[i].h)j++;
       if(j-i>=3){
          std::vector<int> Q;
          for(size_t k=i;k<j;k++){Q.push_back(R[k].a);Q.push_back(R[k].b);}
          std::sort(Q.begin(),Q.end());Q.erase(std::unique(Q.begin(),Q.end()),Q.end());
          for(int u:Q)std::cout<<u<<" ";std::cout<<"\n";
       }
       i=j;
   }
}
