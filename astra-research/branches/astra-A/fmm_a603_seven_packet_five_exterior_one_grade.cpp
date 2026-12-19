#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <chrono>
using U=uint32_t;using Z=__uint128_t;using Q=uint64_t;
struct A256{
 std::array<Q,4>B{};
 operator bool()const{return B[0]|B[1]|B[2]|B[3];}
 bool operator<(A256 const&y)const{for(int j=3;j>=0;j--)if(B[j]!=y.B[j])return B[j]<y.B[j];return false;}
 bool operator==(A256 const&y)const{return B==y.B;}
 void add(U q){B[q>>6]^=1ull<<(q&63);}
 int hi()const{for(int k=3;k>=0;k--)if(B[k])return 64*k+63-__builtin_clzll(B[k]);return -1;}
 bool at(U q)const{return B[q>>6]>>(q&63)&1;}
 A256 operator^(A256 const&x)const{auto a=*this;for(U i=0;i<4;i++)a.B[i]^=x.B[i];return a;}
};
struct E256{
 std::array<A256,256>B{};
 bool put(A256 x){while(x){int k=x.hi();if(B[k])x=x^B[k];else{B[k]=x;return true;}}return false;}
 A256 rem(A256 x)const{for(int k=x.hi();k>=0;k--)if(x.at(k)&&B[k])x=x^B[k];return x;}
};
int high(Z x){unsigned long long z=x>>64;return z?127-__builtin_clzll(z):63-__builtin_clzll((unsigned long long)x);}
struct E{
 std::array<Z,128>B{};
 bool put(Z x){while(x){int k=high(x);if(B[k])x^=B[k];else{B[k]=x;return true;}}return false;}
 Z rem(Z x)const{for(int k=x?high(x):-1;k>=0;k--)if((x>>k&1)&&B[k])x^=B[k];return x;}
};
unsigned pc(U u){return __builtin_popcount(u);}
struct Case {unsigned id,di,dj,p,expected;std::vector<std::array<U,3>>T;};
int run(Case const&c,bool flip,unsigned cap){
 const unsigned di=flip?c.dj:c.di,dj=flip?c.di:c.dj,p=flip?4-c.p:c.p;
 std::vector<std::array<U,3>>T=c.T;
 if(flip)for(auto&t:T)std::swap(t[0],t[2]);
 std::vector<U> X,Y;std::array<int,32>idx;idx.fill(-1);
 for(U k=0;k<32;k++){
  if(pc(k)==p)X.push_back(k);
  if(pc(k)==p+1){idx[k]=int(Y.size());Y.push_back(k);}
 }
 assert(X.size()*di<=256&&Y.size()*dj<=256&&dj*5<=128);
 std::vector<A256>Mat(X.size()*di);std::vector<Z>Target(di,0);
 for(auto t:T){
  for(U i=t[0];i;i&=i-1){
   U ii=__builtin_ctz(i);for(U b=t[1];b;b&=b-1)Target[ii]^=Z(t[2])<<(dj*__builtin_ctz(b));
   for(U q=0;q<X.size();q++)for(U b=t[1]&~X[q];b;b&=b-1){
    U r=idx[X[q]|(b&-b)];
    for(U u=t[2];u;u&=u-1)Mat[q*di+ii].add(dj*r+__builtin_ctz(u));
   }
  }
 }
 E256 F;U r=0;for(auto z:Mat)r+=F.put(z);assert(r==c.expected);
 std::map<A256,std::vector<Z>> Pools;U pairs=0;uint64_t gradealloc=0;
 for(U b=1;b<32;b++){
  std::array<std::array<A256,24>,10>L{};
  for(U q=0;q<X.size();q++)for(U u=0;u<dj;u++){
   A256 z;for(U s=b&~X[q];s;s&=s-1)z.add(idx[X[q]|(s&-s)]*dj+u);
   L[q][u]=F.rem(z);
  }
  auto dy=[&](U u){Z x=0;for(U v=b;v;v&=v-1)x|=Z(u)<<(dj*__builtin_ctz(v));return x;};
  for(U lam=0;lam<(1u<<X.size());lam++){
   E H;U ref=lam?__builtin_ctz(lam):0;
   for(U j=0;j<X.size();j++){
    if(lam&&j==ref)continue;
    std::array<U,256> K{};
    for(U u=0;u<dj;u++){
     A256 z=L[j][u];
     if(lam>>j&1)z=z^L[ref][u];
     while(z){U p0=z.hi();z.add(p0);K[p0]|=1u<<u;}
    }
    for(U k:K)if(k)H.put(k);
   }
   std::vector<U> basis;
   for(U j=0;j<dj;j++)if(!H.B[j]){
    U x=1u<<j;
    for(U q=0;q<dj;q++)if(H.B[q]&&pc(U(H.B[q])&x)%2)x|=1u<<q;
    basis.push_back(x);
   }
   if(!lam){for(U x:basis)Pools[A256{}].push_back(dy(x));continue;}
   E256 A;std::vector<std::pair<A256,U>> G;
   for(U x:basis){
    A256 z;for(U s=x;s;s&=s-1)z=z^L[ref][__builtin_ctz(s)];
    if(z&&A.put(z))G.push_back({z,x});
   }
   if(G.size()>20||gradealloc+(1ull<<G.size())>cap){
    std::cout<<"CAP "<<c.id<<" "<<flip<<" "<<b<<" "<<lam<<" "<<G.size()<<" "<<gradealloc<<"\n";return 2;
   }
   gradealloc+=1ull<<G.size();
   for(U g=1;g<(1u<<G.size());g++){
    A256 z;U u=0;for(U s=g;s;s&=s-1){auto [t,y]=G[__builtin_ctz(s)];z=z^t;u^=y;}
    assert(z&&u);Pools[z].push_back(dy(u));pairs++;
   }
  }
 }
 E G;for(Z u:Pools[A256{}])G.put(u);
 U labels=0,maxc=0;bool pure=false;
 for(auto &[grade,A]:Pools){
  E W=G;for(Z v:A)W.put(v);
  U z=0;for(Z y:Target)z+=!W.rem(y);maxc=std::max(maxc,z);
  if(z==Target.size()){labels++;if(!grade)pure=true;}
 }
 std::cout<<"CASE "<<c.id<<" "<<flip<<" "<<di<<" "<<dj<<" "<<p<<" "<<Pools.size()<<" "<<pairs<<" "<<Pools[A256{}].size()<<" "<<labels<<" "<<maxc<<" "<<pure<<" "<<gradealloc<<"\n"<<std::flush;
 return labels?1:0;
}
int main(int argc,char**argv){
 U cap=argc>1?atoi(argv[1]):10000000;
 unsigned n;std::cin>>n;
 for(U i=0;i<n;i++){
  Case c;U N;std::cin>>c.id>>c.di>>c.dj>>c.p>>c.expected>>N;c.T.resize(N);for(auto&t:c.T)for(auto&x:t)std::cin>>x;
  run(c,false,cap);run(c,true,cap);
 }
}
