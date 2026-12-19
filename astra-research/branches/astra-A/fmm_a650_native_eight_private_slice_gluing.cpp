#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <chrono>
using U=uint32_t;using Z=uint64_t;
struct Sig {std::array<std::array<Z,4>,7> B{};std::array<U,3>P{};U R=0;};
unsigned pc(U u){return __builtin_popcount(u);}
std::array<Z,4> span(std::vector<U>const&v){
 std::array<Z,4> S{};S[0]=1;
 for(U u:v){auto P=S;for(U k=0;k<4;k++)for(Z p=P[k];p;p&=p-1){U a=64*k+__builtin_ctzll(p);a^=u;S[a>>6]|=1ull<<(a&63);}}
 return S;
}
unsigned dim(std::array<Z,4> const&S){U k=0;for(Z n:S)k+=__builtin_popcountll(n);assert(k&&(k&(k-1))==0);return __builtin_ctz(k);}
int main(int argc,char**argv){
 U seconds=argc>1?atoi(argv[1]):50;
 auto t0=std::chrono::steady_clock::now();
 auto done=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()>=seconds;};
 U n;std::cin>>n;std::mt19937 rr(650);
 for(U j=0;j<n;j++){
  U cs,a,d,v,b,k,H;std::cin>>cs>>a>>d>>v>>b>>k>>H;
  assert((k==2||k==3)&&d<=6&&v<=8&&b<=6);
  std::vector<std::array<U,3>>T(H);for(auto&t:T)for(U&i:t)std::cin>>i;
  std::vector<std::array<Z,4>> M(1u<<d);std::vector<U> R(1u<<d);
  for(U q=0;q<M.size();q++){
   std::vector<U>H(b,0);for(auto t:T)if(pc(t[0]&q)&1)
    for(U u=t[2];u;u&=u-1)H[__builtin_ctz(u)]^=t[1];
   M[q]=span(H);R[q]=dim(M[q]);
  }
  U m=1u<<(k-1),N=2*m-1,target=31*m;
  if(3*v*N<=target){std::cout<<"CAPACITY "<<cs<<" "<<a<<" "<<3*v*N<<" "<<target<<"\n";continue;}
  std::vector<Sig> L;
  for(U x=0;x<M.size();x++)for(U y=0;y<M.size();y++)for(U z=0;z<(k==2?1:M.size());z++){
   std::array<U,8>P{0,x,y,x^y,z,x^z,y^z,x^y^z};
   U total=0;for(U j=1;j<=N;j++)total+=R[P[j]];
   if(total<=7*m)continue;
   Sig H;H.P={x,y,z};H.R=total;
   for(U q=0;q<N;q++)H.B[q]=M[P[q+1]];L.push_back(H);
  }
  assert(!L.empty());
  auto score=[&](std::array<U,4>const&P){
   U r=0;for(U w:P)r+=L[w].R;
   if(r+1<target)return r;
   for(U i=0;i<N;i++){
    std::array<Z,4>S{};
    for(U j=0;j<4;j++)S[j]=L[P[0]].B[i][j]&L[P[1]].B[i][j]&L[P[2]].B[i][j]&L[P[3]].B[i][j];
    r-=dim(S);
   }
   return r;
  };
  U best=0,local=0,iter=0;std::array<U,4> P{},Best{};
  for(U tr=0;tr<140000;tr++){
   if(!(tr&1023)&&done())break;
   ++iter;auto Y=P;U s=rr()%37;
   if(!tr||!s)for(U&w:Y)w=rr()%L.size();
   else if(s==1&&best)Y=Best;
   else Y[rr()%4]=rr()%L.size();
   U r=score(Y);if(r>=local||s<=2){P=Y;local=r;}
   if(r>best){best=r;Best=Y;}
   if(best>target)break;
  }
  std::cout<<"RESULT "<<cs<<" "<<a<<" "<<k<<" "<<L.size()<<" "<<iter<<" "<<best<<" "<<target;
  for(U z:Best)for(U i=0;i<k;i++)std::cout<<" "<<L[z].P[i];std::cout<<"\n"<<std::flush;
 }
}
