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
 std::map<std::vector<A256>,std::vector<Z>> Pool;
 std::array<unsigned long long,6> cnt{};unsigned maxgrade=3;
 std::array<E,6> Total;
 for(U b=1;b<32;b++){
  std::array<std::array<A256,24>,10>L{};
  for(U q=0;q<X.size();q++)for(U u=0;u<dj;u++){
   A256 z;for(U s=b&~X[q];s;s&=s-1)z.add(idx[X[q]|(s&-s)]*dj+u);
   L[q][u]=F.rem(z);
  }
  std::array<A256,10>C{};
  for(U g0=1;g0<(1u<<dj);g0++){
   U toggle=__builtin_ctz(g0),u=g0^(g0>>1);std::array<A256,3>B{};std::array<int,3>P{};U r=0;
   for(U q=0;q<X.size();q++)C[q]=C[q]^L[q][toggle];
   for(U j=0;j<X.size();j++){
    A256 z=C[j];for(U k=0;k<r;k++)if(z.at(P[k]))z=z^B[k];
    if(z){if(r==maxgrade){r++;break;}P[r]=z.hi();B[r++]=z;}
   }
   if(r>maxgrade)continue;
   cnt[r]++;
   Z z=0;for(U v=b;v;v&=v-1)z|=Z(u)<<(dj*__builtin_ctz(v));
   Total[r].put(z);
   std::vector<A256>G;
   for(U k=0;k<r;k++){
    A256 a=B[k];for(int j=int(r)-1;j>int(k);j--)if(a.at(P[j]))a=a^B[j];
    G.push_back(a);
   }
   std::sort(G.begin(),G.end());Pool[G].push_back(z);
  }
 }
 std::cout<<"CASE "<<c.id<<" "<<flip<<" "<<di<<" "<<dj<<" "<<p<<" "<<Pool.size();for(U k=0;k<=maxgrade;k++)std::cout<<" "<<cnt[k];std::cout<<"\n";
 E S;
 for(U k=0;k<=maxgrade;k++){
  for(Z x:Total[k].B)if(x)S.put(x);
  U z=0;for(Z t:Target)z+=!S.rem(t);
  U n=0;for(Z x:S.B)n+=x!=0;
  std::cout<<"MAX "<<c.id<<" "<<flip<<" "<<k<<" "<<z<<" "<<n<<"\n";
 }
 std::map<std::pair<U,U>,unsigned>hist;
 for(auto&[G,Z]:Pool)hist[{G.size(),Z.size()}]++;
 for(const auto &[z,n]:hist)std::cout<<"HIST "<<c.id<<" "<<flip<<" "<<z.first<<" "<<z.second<<" "<<n<<"\n";
 return 0;
}

int main(int argc,char**argv){
 U cap=argc>1?atoi(argv[1]):10000000;
 unsigned n;std::cin>>n;
 for(U i=0;i<n;i++){
  Case c;U N;std::cin>>c.id>>c.di>>c.dj>>c.p>>c.expected>>N;c.T.resize(N);for(auto&t:c.T)for(auto&x:t)std::cin>>x;
  bool f=c.di<c.dj;run(c,f,cap);
 }
}
