#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
unsigned rk(std::vector<U>const&A){U P[10]={};unsigned r=0;for(U x:A)while(x){int i=31-__builtin_clz(x);if(P[i])x^=P[i];else{P[i]=x;r++;break;}}return r;}
unsigned labelrank(std::array<U,15>const&B,U x){std::vector<U>V;for(U p=x;p;p&=p-1)V.push_back(B[__builtin_ctz(p)]);return rk(V);}
int main(){
 unsigned n;std::cin>>n;std::map<std::array<unsigned,5>,uint64_t>H;unsigned long long packets=0;unsigned ct=0;
 for(unsigned sample=0;sample<n;sample++){
  std::array<U,15>A{},B{},C{};for(unsigned i=0;i<15;i++)std::cin>>A[i]>>B[i]>>C[i];
  std::array<U,1<<15>u{},v{},w{};
  for(U x=1;x<(1u<<15);x++){
   U i=__builtin_ctz(x),y=x&(x-1);u[x]=u[y]^A[i];v[x]=v[y]^B[i];w[x]=w[y]^C[i];
  }
  for(U m=63;m<(1u<<15);){
   ++packets;
   U alpha=0,beta=0;unsigned ua=0,wb=0;
   for(U q=m;q;q=(q-1)&m){if(!u[q]){alpha=q;ua++;}if(!w[q]){beta=q;wb++;}}
   if(ua&&wb){
    unsigned x=labelrank(B,alpha),y=labelrank(B,beta);unsigned z=0;
    for(U p=m;p;p&=p-1)z|=1u<<__builtin_ctz(p);
    bool overlap=(alpha&beta)!=0;
    H[{ua,wb,x,y,overlap}]++;
    if(ua>1||wb>1||(overlap&&std::min(x,y)<=2)){
     ct++;if(ct<=2048)std::cout<<"GAP "<<sample<<" "<<m<<" "<<ua<<" "<<wb<<" "<<alpha<<" "<<beta<<" "<<x<<" "<<y<<" "<<labelrank(B,m)<<"\n";
    }
   }
   U low=m&-m,r=m+low;m=(((r^m)>>2)/low)|r;
  }
 }
 for(const auto &[z,n]:H){std::cout<<"HIST";for(auto x:z)std::cout<<" "<<x;std::cout<<" "<<n<<"\n";}
 std::cout<<"DONE "<<n<<" "<<packets<<" "<<ct<<"\n";
}
