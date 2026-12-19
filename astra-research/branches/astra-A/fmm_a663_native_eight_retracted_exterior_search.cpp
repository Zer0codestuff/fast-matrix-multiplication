#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <chrono>
#include <random>
using U=uint32_t;using Z=uint64_t;
struct A1024{
 std::array<Z,16>B{};
 void flip(U x){B[x>>6]^=1ull<<(x&63);}
 int hi()const{for(int j=15;j>=0;j--)if(B[j])return 64*j+63-__builtin_clzll(B[j]);return -1;}
 A1024 operator^(A1024 const&x)const{auto q=*this;for(U i=0;i<16;i++)q.B[i]^=x.B[i];return q;}
};
U pc(U u){return __builtin_popcount(u);}
struct Case{U id,variant,g,prior,axis,c,p;std::array<U,3>D;std::vector<U>H;std::vector<std::array<U,3>>T;};
unsigned binom(U n,U k){U a=1;for(U i=0;i<k;i++)a=a*(n-i)/(i+1);return a;}
unsigned ranku(std::vector<U>const&L){std::array<U,32>B{};unsigned r=0;for(U x:L)while(x){int k=31-__builtin_clz(x);if(B[k])x^=B[k];else{B[k]=x;r++;break;}}return r;}
struct Spec{
 U k,c,p,i,j,s,t;std::array<std::array<int,7>,36>F{};
 Spec(U k,U c,U p):k(k),c(c),p(p){
  i=k==0?1:0;j=k==2?1:2;
  s=t=0;std::array<int,128>Y;Y.fill(-1);
  for(U x=0;x<(1u<<c);x++)if(pc(x)==p+1)Y[x]=t++;
  for(U x=0;x<(1u<<c);x++)if(pc(x)==p){
   for(U q=0;q<c;q++)F[s][q]=(x>>q&1)?-1:Y[x|(1u<<q)];s++;
  }
 }
 unsigned rank(const Case&X,const std::vector<U>&H)const{
  U a=X.D[i],b=X.D[j];if(s*a>1024||t*b>1024)return 0;
  std::vector<A1024>M(s*a);
  for(auto u:X.T){U q=0;for(U z=0;z<c;z++)q|=(pc(u[k]&H[z])&1)<<z;
   for(U e=0;e<s;e++)for(U bits=q;bits;bits&=bits-1){
    int f=F[e][__builtin_ctz(bits)];if(f<0)continue;
    for(U v=u[i];v;v&=v-1){
     auto& K=M[e*a+__builtin_ctz(v)];
     for(U x=u[j];x;x&=x-1)K.flip(f*b+__builtin_ctz(x));
    }
   }
  }
  std::array<A1024,1024>B{};std::array<bool,1024>V{};unsigned r=0;
  for(auto x:M)for(int j0=x.hi();j0>=0;j0=x.hi()){
   if(V[j0])x=x^B[j0];else{V[j0]=true;B[j0]=x;r++;break;}
  }
  return r;
 }
};
int main(int argc,char**argv){
 U per=argc>1?atoi(argv[1]):1000;U secs=argc>2?atoi(argv[2]):70;U n;std::cin>>n;
 auto now=std::chrono::steady_clock::now();std::mt19937 g(610);
 for(U it=0;it<n;it++){
  Case X;U N;std::cin>>X.id>>X.variant>>X.g>>X.prior>>X.axis>>X.c>>X.p>>X.D[0]>>X.D[1]>>X.D[2]>>N;X.H.resize(X.c);for(auto&x:X.H)std::cin>>x;X.T.resize(N);for(auto&t:X.T)for(auto&x:t)std::cin>>x;
  bool done=false;U eval=0,maxg=1000;
  for(auto cp:std::array<std::array<U,2>,9>{{{4,1},{4,2},{5,2},{6,2},{6,3},{5,1},{5,3},{7,3},{3,1}}}){
   if(done)break;
   U c=cp[0],p=cp[1],den=binom(c-1,p);
   for(U k=0;k<3;k++){
    Spec S(k,c,p);U d=X.D[k];unsigned cutoff=(31-X.g)*den;
    if(S.s*X.D[S.i]+6<cutoff||S.t*X.D[S.j]+6<cutoff)continue;
    unsigned best=0,local=0;std::vector<U>H(c),B;
    if(k==X.axis&&c==X.c&&p==X.p&&X.prior){H=X.H;local=best=S.rank(X,H);assert(best==X.prior);B=H;}
    for(U tr=0;tr<per;tr++){
     if(!(++eval&63)&&std::chrono::duration<double>(std::chrono::steady_clock::now()-now).count()>secs)break;
     auto Q=H;U type=g()%24;
     if(!tr||type==0){for(U &q:Q)q=g()&((1u<<d)-1);}
     else if(type==1&&!B.empty())Q=B;
     else{U x=1+(g()%8==0);for(U j=0;j<x;j++)Q[g()%c]^=1u<<(g()%d);}
     if(ranku(Q)!=c)continue;
     U v=S.rank(X,Q);assert(v<=X.T.size()*den);
     if(v>=local||type<4){H=Q;local=v;}
     if(v>best){best=v;B=Q;}
     if(best>cutoff){done=true;break;}
    }
    if(!B.empty()){
     if(best>cutoff||cutoff-best<=maxg){
      maxg=best>cutoff?0:cutoff-best;
      std::cout<<"BEST "<<X.id<<" "<<X.variant<<" "<<X.g<<" "<<k<<" "<<c<<" "<<p<<" "<<best<<" "<<(int(cutoff)-int(best));
      for(U v:B)std::cout<<" "<<v;std::cout<<"\n"<<std::flush;
     }
    }
    if(done)break;
   }
   if(std::chrono::duration<double>(std::chrono::steady_clock::now()-now).count()>secs)break;
  }
  std::cout<<"CASE "<<X.id<<" "<<X.variant<<" "<<eval<<" "<<done<<"\n"<<std::flush;
  if(std::chrono::duration<double>(std::chrono::steady_clock::now()-now).count()>secs)break;
 }
}
