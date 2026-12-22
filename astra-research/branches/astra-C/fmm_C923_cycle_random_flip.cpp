#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <utility>
#include <vector>
using T=std::array<uint32_t,3>;
struct F{int i,j,k;T x,y;};
using V=std::vector<T>;
unsigned count(const V& a,T x){return std::count(a.begin(),a.end(),x);}
bool check(int n,const V& x){
 uint32_t E[24][24]{};uint32_t M[24][24]{};
 for(int i=0;i<n;++i)for(int z=0;z<2;++z)for(int l=0;l<2;++l)E[2*i+l][2*((i+z)%n)+l]^=1u<<(2*i+z);
 for(auto t:x)for(int i=0;i<2*n;++i)if((t[0]>>i)&1)for(int j=0;j<2*n;++j)if((t[1]>>j)&1)M[i][j]^=t[2];
 for(int i=0;i<2*n;++i)for(int j=0;j<2*n;++j)if(M[i][j]!=E[i][j])return false;
 return true;
}
void canon(V& a){
 std::sort(a.begin(),a.end());
 V b;
 for(auto t:a){if(!t[0]||!t[1]||!t[2])continue;if(!b.empty()&&t==b.back())b.pop_back();else b.push_back(t);}
 a.swap(b);
}
void reduce(V&a){
 bool yes=1;
 while(yes){
  yes=0;
  for(int i=0;i<(int)a.size()&&!yes;++i)for(int j=i+1;j<(int)a.size();++j){
   unsigned same=0;for(int k=0;k<3;++k)same+=a[i][k]==a[j][k];
   if(same!=2)continue;
   for(int k=0;k<3;++k)if(a[i][k]!=a[j][k])a[i][k]^=a[j][k];
   a.erase(a.begin()+j);canon(a);yes=1;break;
  }
 }
}
int main(int argc,char**argv){
 int n=std::stoi(argv[1]);int N=std::stoi(argv[2]);unsigned seed=std::stoul(argv[3]);
 assert(n<=12);
 std::mt19937 gen(seed);V a0;
 for(int i=0;i<n;++i)for(int z=0;z<2;++z)for(int l=0;l<2;++l)
  a0.push_back({1u<<(2*i+l),1u<<(2*((i+z)%n)+l),1u<<(2*i+z)});
 canon(a0);
 assert(check(n,a0));
 V best=a0,a=a0;
 int split=0,iter=0;std::vector<std::array<int,3>> choices;
 for(;iter<N;++iter){
  if(iter%1500==0)a=(iter%4500)?best:a0;
  choices.clear();
  for(int i=0;i<(int)a.size();++i)for(int j=i+1;j<(int)a.size();++j)for(int k=0;k<3;++k)
   if(a[i][k]==a[j][k])choices.push_back({i,j,k});
  if(choices.empty() || ((gen()%32)==0 && a.size()<=best.size())){
   int i=gen()%a.size(),h=gen()%3,j=gen()%a.size();
   T t=a[i];uint32_t v=a[j][h];if(v==t[h])v^=1u<<(gen()%(2*n));
   a[i][h]^=v;t[h]=v;a.push_back(t);++split;
  }else{
   auto [i,j,k]=choices[gen()%choices.size()];
   if(gen()&1)std::swap(i,j);
   int f=(k+1)%3,g=(k+2)%3;if(gen()&1)std::swap(f,g);
   a[i][f]^=a[j][f];a[j][g]^=a[i][g];
  }
  canon(a);reduce(a);
  if(a.size()<best.size()){
   assert(check(n,a));best=a;
   std::cout<<"NEW n="<<n<<" terms="<<a.size()<<" step="<<iter<<"\n";
   for(T t:a)std::cout<<t[0]<<","<<t[1]<<","<<t[2]<<"\n";
   if(a.size()<=4*n-2)break;
  }
 }
 assert(check(n,best));std::cout<<"done n="<<n<<" best="<<best.size()<<" steps="<<iter<<" split="<<split<<"\n";
}
