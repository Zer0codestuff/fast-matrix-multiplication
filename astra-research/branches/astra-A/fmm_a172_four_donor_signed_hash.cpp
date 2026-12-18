#include <array>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <iostream>
using Z=uint64_t;
struct Rel{Z key;uint32_t val;};
int main(int argc,char**argv){
   int N,p;std::cin>>N>>p;if(N>4095||p>65536)return 2;
   std::vector<std::array<int,3>>V(N);
   for(auto&a:V)std::cin>>a[0]>>a[1]>>a[2];
   std::vector<Rel> R;R.reserve(size_t(N)*(N-1));int zeros=0;
   for(int i=0;i<N;i++)for(int j=0;j<i;j++)for(int b:{1,-1}){
       std::array<int,3>w;
       for(int a=0;a<3;a++)w[a]=(V[i][a]+b*V[j][a]+p)%p;
       int q=w[0]?w[0]:w[1]?w[1]:w[2];
       if(!q)++zeros;
       bool neg=q>p/2;
       if(neg)for(int a=0;a<3;a++)w[a]=w[a]?(p-w[a]):0;
       Z h=Z(w[0])|(Z(w[1])<<16)|(Z(w[2])<<32);
       uint32_t v=uint32_t(i)|(uint32_t(j)<<12)|(uint32_t(b<0)<<24)|(uint32_t(neg)<<25);
       R.push_back({h,v});
   }
   std::sort(R.begin(),R.end(),[](auto u,auto v){return u.key<v.key;});
   for(size_t a=0;a<R.size();){
      size_t b=a+1;while(b<R.size()&&R[b].key==R[a].key)b++;
      if(b-a>=2){
         for(size_t i=a;i<b;i++)std::cout<<R[i].val<<" ";std::cout<<"\n";
      }
      a=b;
   }
   std::cerr<<"zero "<<zeros<<" total "<<R.size()<<"\n";
}
