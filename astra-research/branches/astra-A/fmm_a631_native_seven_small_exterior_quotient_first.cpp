#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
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
 const unsigned di=flip?c.dj:c.di,dj=flip?c.di:c.dj,p=flip?3-c.p:c.p;
 std::vector<std::array<U,3>>T=c.T;
 if(flip)for(auto&t:T)std::swap(t[0],t[2]);
 std::vector<U> X,Y;std::array<int,32>idx;idx.fill(-1);
 for(U k=0;k<16;k++){
  if(pc(k)==p)X.push_back(k);
  if(pc(k)==p+1){idx[k]=int(Y.size());Y.push_back(k);}
 }
 assert(X.size()*di<=256&&Y.size()*dj<=256&&dj*4<=128);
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
 std::array<unsigned long long,6> cnt{};unsigned maxgrade=cap;
 std::array<E,6> Total;
 for(U b=1;b<16;b++){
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
 using Key=std::vector<A256>;
 auto canon=[&](Key const& A,U cap){
  std::array<A256,4>B{};unsigned r=0;
  for(A256 a:A){
   for(U q=0;q<r;q++)if(a.at(B[q].hi()))a=a^B[q];
   if(!a)continue;
   if(r==cap)return Key{};
   unsigned k=r;while(k&&B[k-1].hi()<a.hi()){B[k]=B[k-1];k--;}B[k]=a;r++;
  }
  for(int j=int(r)-1;j>=0;j--)for(int k=j-1;k>=0;k--)if(B[k].at(B[j].hi()))B[k]=B[k]^B[j];
  Key a(B.begin(),B.begin()+r);std::sort(a.begin(),a.end());return a;
 };
 std::map<Key,std::vector<Z>> Fixed;for(auto &[g,v]:Pool){auto G=canon(g,3);auto&V=Fixed[G];V.insert(V.end(),v.begin(),v.end());}
 std::array<std::set<Key>,4> K;
 for(auto const&[g,v]:Fixed)K[g.size()].insert(g);
 K[0].insert(Key{});
 std::vector<Key> A1(K[1].begin(),K[1].end()),A2(K[2].begin(),K[2].end());
 std::cout<<"ATOM_SPACES "<<c.id<<" "<<flip<<" "<<A1.size()<<" "<<A2.size()<<" "<<K[3].size()<<"\n"<<std::flush;
 if(maxgrade>=2)for(U i=0;i<A1.size();i++)for(U j=i+1;j<A1.size();j++){
  Key x=A1[i];x.insert(x.end(),A1[j].begin(),A1[j].end());auto v=canon(x,2);if(v.size()==2)K[2].insert(v);
  if(maxgrade>=3)for(U k=j+1;k<A1.size();k++){
   auto y=x;y.insert(y.end(),A1[k].begin(),A1[k].end());auto u=canon(y,3);if(u.size()==3)K[3].insert(u);
  }
 }
 if(maxgrade>=3)for(auto &x:A2)for(auto &y:A1){
  Key a=x;a.insert(a.end(),y.begin(),y.end());auto b=canon(a,3);if(b.size()==3)K[3].insert(b);
 }
 std::map<A256,std::vector<U>> Bucket;
 if(maxgrade>=3)for(U i=0;i<A2.size();i++){
  auto &g=A2[i];for(auto q:{g[0],g[1],g[0]^g[1]})Bucket[q].push_back(i);
 }
 for(auto &[g,P]:Bucket)for(U i=0;i<P.size();i++)for(U j=i+1;j<P.size();j++){
  auto &x=A2[P[i]], &y=A2[P[j]];Key a=x;a.insert(a.end(),y.begin(),y.end());auto b=canon(a,3);if(b.size()==3)K[3].insert(b);
 }
 unsigned q0=0;
 for(unsigned r=0;r<=maxgrade;r++){
  unsigned n=0,passed=0,high=0,atoms=0;
  for(auto &x:K[r]){
   std::vector<A256> Direction;
   for(U u=1;u<(1u<<r);u++){A256 a;for(U p=u;p;p&=p-1)a=a^x[__builtin_ctz(p)];Direction.push_back(a);}
   std::set<Key> I={Key{},x};
   for(auto a:Direction)I.insert(Key{a});
   if(r==3)for(auto a:Direction)for(auto b:Direction)if(!(a==b))I.insert(canon(Key{a,b},2));
   E S;std::vector<Z> L;
   for(auto &x:I){auto g=Fixed.find(x);if(g!=Fixed.end())for(Z y:g->second){S.put(y);L.push_back(y);}}
   unsigned c0=0;for(Z z:Target)c0+=!S.rem(z);
   high=std::max(high,c0);++n;
   if(c0!=Target.size())continue;
   ++passed;atoms=std::max(atoms,unsigned(L.size()));q0++;
   std::cout<<"PASS "<<c.id<<" "<<flip<<" "<<r<<" "<<q0<<" "<<dj<<" "<<L.size();
   for(Z y:L)std::cout<<" "<<(Q)(y>>64)<<" "<<(Q)y;
   std::cout<<"\n";
  }
  std::cout<<"GRADE "<<c.id<<" "<<flip<<" "<<r<<" "<<n<<" "<<passed<<" "<<high<<" "<<atoms<<"\n"<<std::flush;
 }
 return 0;
}

int main(int argc,char**argv){
 U cap=argc>1?atoi(argv[1]):10000000;
 unsigned n;std::cin>>n;
 for(U i=0;i<n;i++){
  Case c;U N;std::cin>>c.id>>c.di>>c.dj>>c.p>>c.expected>>N;c.T.resize(N);for(auto&t:c.T)for(auto&x:t)std::cin>>x;
  bool f=(c.p==1);run(c,f,3);run(c,!f,2);
 }
}
