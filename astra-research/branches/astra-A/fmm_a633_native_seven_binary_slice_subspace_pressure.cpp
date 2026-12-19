#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <tuple>
#include <vector>
#include <chrono>
using U=uint32_t;using Z=uint64_t;
struct T {std::array<U,3>d;std::vector<std::array<U,3>>tr;};
unsigned pc(U a){return __builtin_popcount(a);}
Z spans(std::vector<U>const&v){Z S=1;for(U x:v){Z old=S;for(;old;old&=old-1)S|=1ull<<(__builtin_ctzll(old)^x);}return S;}
unsigned dim(Z s){assert(s&1);unsigned n=__builtin_popcountll(s);assert((n&(n-1))==0);return __builtin_ctz(n);}
std::vector<uint8_t> table(T const&T0,U a){
 U d=T0.d[a], n=1u<<d, m=n-1;std::vector<uint8_t>R;
 if(a==1){
  std::vector<unsigned>L(n,0);for(U q=0;q<n;q++){
   std::vector<U>V(T0.d[0],0);for(auto t:T0.tr)if(pc(t[a]&q)&1)
    for(U x=t[0];x;x&=x-1)V[__builtin_ctz(x)]^=t[2];
   L[q]=dim(spans(V));
  }
  R.resize(1u<<(d*3));
  for(U i=0,u=0;i<n;i++)for(U j=0;j<n;j++)for(U k=0;k<n;k++,u++)R[u]=L[i]+L[j]+L[k]+L[i^j^k];
 } else{
  const U p=2-a;std::vector<unsigned>L(n,0);std::vector<Z>V(n);
  for(U q=0;q<n;q++){
   std::vector<U>Y(T0.d[p],0);
   for(auto t:T0.tr)if(pc(t[a]&q)&1)
    for(U x=t[p];x;x&=x-1)Y[__builtin_ctz(x)]^=t[1];
   V[q]=spans(Y);L[q]=dim(V[q]);
  }
  R.resize(1u<<(d*4));
  for(U l=0,u=0;l<n;l++)for(U k=0;k<n;k++)for(U j=0;j<n;j++)for(U i=0;i<n;i++,u++)R[u]=L[i]+L[j]+L[k]+L[l]-dim(V[i]&V[j]&V[k]&V[l]);
 }
 return R;
}
int main(int argc,char**argv){
 U seconds=argc>1?atoi(argv[1]):40;U N;std::cin>>N;auto start=std::chrono::steady_clock::now();std::mt19937 rr(633);
 for(U type=0;type<N;type++){U id,M;T X;std::cin>>id>>X.d[0]>>X.d[1]>>X.d[2]>>M;X.tr.resize(M);for(auto&t:X.tr)for(U&i:t)std::cin>>i;
  for(U a=0;a<3;a++){
   auto V=table(X,a);U maxr=*std::max_element(V.begin(),V.end());
   std::vector<U>S;std::vector<Z>hist(maxr+1);
   for(U q=1;q<V.size();q++){hist[V[q]]++;if(V[q]+1>=maxr)S.push_back(q);}
   std::cout<<"TABLE "<<id<<" "<<a<<" "<<V.size()<<" "<<maxr;for(Z n:hist)std::cout<<" "<<n;std::cout<<"\n"<<std::flush;
   std::array<U,6>Best{};
   for(U d=2;d<=6;d++){
    U test=0,h=1u<<(d-1),target=27*h,top=0;std::array<U,6>P0{};if((2*h-1)*maxr+10<target)continue;
    std::array<U,64>C{};auto check=[&](std::array<U,6>const&P){
     U r=0;for(U i=1;i<2*h;i++){C[i]=C[i&(i-1)]^P[__builtin_ctz(i)];if(!C[i])return 0u;r+=V[C[i]];}return r;
    };
    auto record=[&](std::array<U,6> const&P,U r){if(r<=top)return;top=r;Best=P;};
    if(d==2){
     U n=0;for(U x:S)if(V[x]==maxr&&n++<2000)for(U y:S)if(x!=y){
      U r=V[x]+V[y]+V[x^y];record({x,y},r);if(r>=target)break;
     }
    }
    for(U tr=0,local=0;tr<240000;tr++){
     if(!(++test&4095)&&std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>seconds)break;
     auto Q=P0;U type=rr()%26;
     if(!tr||!type){for(U i=0;i<d;i++)Q[i]=S[rr()%S.size()];}
     else if(type==1&&top)Q=Best;
     else{U i=rr()%d;if(type<=4)Q[i]=S[rr()%S.size()];else if(type<=8)Q[i]^=rr()&(V.size()-1);else Q[i]^=1u<<(rr()%__builtin_ctz(V.size()));}
     U r=check(Q);if(r&&(r>=local||type<4)){P0=Q;local=r;}
     record(Q,r);if(r>target)break;
    }
    std::cout<<"BEST "<<id<<" "<<a<<" "<<d<<" "<<top<<" "<<target<<" "<<test;
    for(U i=0;i<d;i++)std::cout<<" "<<Best[i];std::cout<<"\n"<<std::flush;
   }
  }
 }
}
