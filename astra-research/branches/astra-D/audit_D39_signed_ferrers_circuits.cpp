#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
constexpr int P=65521;
int inv[P]; int width,K;
array<array<int,8>,28> arr;
array<array<int,17>,8> basis;
vector<uint32_t> result;
void walk(int j,int n,uint32_t mask){
 for(;j<K;j++){
   array<int,17> w{};for(int a=0;a<width;a++)w[a]=arr[j][a];w[width+n+1]=1;
   int p=0;
   for(;p<width;p++){
     if(!w[p])continue;
     if(!basis[p][p])break;
     const int m=P-w[p];const auto&u=basis[p];
     for(int a=p+1;a<width+n+2;a++){
       w[a]=(w[a]+uint64_t(m)*u[a])%P;
     }
     w[p]=0;
   }
   if(p==width){
     bool good=true;
     for(int a=width;a<width+n+1;a++)if(!w[a]){good=false;break;}
     if(good)result.push_back(mask|(1u<<j));
   }else if(n+1<width){
     int q=inv[w[p]];
     for(int a=p;a<width+n+2;a++)w[a]=(uint64_t(w[a])*q)%P;
     basis[p]=w;
     walk(j+1,n+1,mask|(1u<<j));
     basis[p].fill(0);
   }
 }
}
int main(){
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=(uint64_t(P-P/i)*inv[P%i])%P;
 int F;while(cin>>F){
  set<int> H;for(int a=1;a<4;a++)for(int b=1;b<4;b++)for(int c=1;c<4;c++){
   int m=0;for(int x=0;x<2;x++)for(int y=0;y<2;y++)for(int z=0;z<2;z++){
    if((a&(1<<x))&&(b&(1<<y))&&(c&(1<<z)))m|=1<<(4*x+2*y+z);
   }
   if(m&F)H.insert(m&F);
  }
  vector<int> h(H.begin(),H.end());width=__builtin_popcount(F);K=h.size();
  for(auto &a:basis)a.fill(0);result.clear();
  for(int a=0;a<width;a++)basis[0][a]=1;basis[0][width]=1;
  for(int j=0;j<K;j++){
   int b=0;for(int a=0;a<8;a++)if(F&(1<<a))arr[j][b++]=bool(h[j]&(1<<a));
  }
  walk(0,0,0);
  cout<<F<<" "<<K<<" "<<result.size();for(int j:h)cout<<" "<<j;for(auto u:result)cout<<" "<<u;cout<<"\n";
  cerr<<"F="<<F<<" K="<<K<<" minimal signed box covers="<<result.size()<<"\n";
 }
}
