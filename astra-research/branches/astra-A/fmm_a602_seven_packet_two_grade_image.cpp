#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <chrono>
using U=uint32_t;using Z=__uint128_t;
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
 std::vector<U> X,Y;std::array<int,16>idx;idx.fill(-1);
 for(U k=0;k<16;k++){
  if(pc(k)==p)X.push_back(k);
  if(pc(k)==p+1){idx[k]=int(Y.size());Y.push_back(k);}
 }
 assert(X.size()*di<=128&&Y.size()*dj<=128);
 std::vector<Z>Mat(X.size()*di,0),Target(di,0);
 for(auto t:T){
  for(U i=t[0];i;i&=i-1){
   U ii=__builtin_ctz(i);for(U b=t[1];b;b&=b-1)Target[ii]^=Z(t[2])<<(dj*__builtin_ctz(b));
   for(U q=0;q<X.size();q++)for(U b=t[1]&~X[q];b;b&=b-1){
    U r=idx[X[q]|(b&-b)];Mat[q*di+ii]^=Z(t[2])<<(dj*r);
   }
  }
 }
 E F;U r=0;for(Z z:Mat)r+=F.put(z);assert(r==c.expected);
 using Pair=std::pair<Z,Z>;
 std::map<Z,std::vector<Z>> Pools;std::map<Pair,std::vector<Z>> P2;
 U pairs=0;uint64_t gradealloc=0,gradealloc2=0;
 auto key2=[](Z z,Z w){std::array<Z,3>T={z,w,z^w};std::sort(T.begin(),T.end());return Pair(T[0],T[1]);};
 for(U b=1;b<16;b++){
  std::array<std::array<Z,24>,6>L{};
  for(U q=0;q<X.size();q++)for(U u=0;u<dj;u++){
   Z z=0;for(U s=b&~X[q];s;s&=s-1)z^=Z(1)<<(idx[X[q]|(s&-s)]*dj+u);
   L[q][u]=F.rem(z);
  }
  auto dy=[&](U u){Z x=0;for(U v=b;v;v&=v-1)x|=Z(u)<<(dj*__builtin_ctz(v));return x;};
  if(c.expected==79&&dj==15)for(U x=1;x<16;x++)for(U y=x+1;y<16;y++){
   if((x^y)<y)continue;
   U p0=0,p1=0;bool got=false;
   for(U q=0;q<4&&!got;q++)for(U r=q+1;r<4&&!got;r++){
    U u=((x>>q)&1)|(((y>>q)&1)<<1),v=((x>>r)&1)|(((y>>r)&1)<<1);
    if(u&&v&&u!=v){p0=q;p1=r;got=true;}
   }
   assert(got);E H;
   for(U j=0;j<4;j++)if(j!=p0&&j!=p1){
    U u=((x>>p0)&1)|(((y>>p0)&1)<<1),v=((x>>p1)&1)|(((y>>p1)&1)<<1),w=((x>>j)&1)|(((y>>j)&1)<<1);
    std::array<U,128>K{};
    for(U q=0;q<dj;q++){
     Z a=L[j][q]^(w==u||w==(u^v)?L[p0][q]:0)^(w==v||w==(u^v)?L[p1][q]:0);
     while(a){U p=high(a);a^=Z(1)<<p;K[p]|=1u<<q;}
    }
    for(U k:K)if(k)H.put(k);
   }
   std::vector<U> basis;
   for(U j=0;j<dj;j++)if(!H.B[j]){
    U x=1u<<j;
    for(U q=0;q<dj;q++)if(H.B[q]&&pc(U(H.B[q])&x)%2)x|=1u<<q;
    basis.push_back(x);
   }
   std::array<Pair,256>K{};std::vector<std::pair<Pair,U>> G;
   for(U u:basis){
    Z z0=0,z1=0;for(U s=u;s;s&=s-1){z0^=L[p0][__builtin_ctz(s)];z1^=L[p1][__builtin_ctz(s)];}
    Z z=z0,w=z1;
    while(z||w){
     U p=w?128+high(w):high(z);
     if(K[p].first||K[p].second){z^=K[p].first;w^=K[p].second;}
     else{K[p]={z,w};G.push_back({{z0,z1},u});break;}
    }
   }
   gradealloc2+=1ull<<G.size();
   if(gradealloc2>10*cap){std::cout<<"CAP2 "<<c.id<<" "<<flip<<" "<<gradealloc2<<"\n";return 2;}
   for(U g=1;g<(1u<<G.size());g++){
    Z z=0,w=0;U u=0;
    for(U s=g;s;s&=s-1){auto [t,p]=G[__builtin_ctz(s)];z^=t.first;w^=t.second;u^=p;}
    if(z&&w&&z!=w)P2[key2(z,w)].push_back(dy(u));
   }
  }
  for(U lam=0;lam<(1u<<X.size());lam++){
   // Homogeneous annihilator equations in the dj support coordinates.
   E H;U ref=lam?__builtin_ctz(lam):0;
   for(U j=0;j<X.size();j++){
    if(lam&&j==ref)continue;
    std::array<U,128> K{};
    for(U u=0;u<dj;u++){
     Z z=L[j][u];
     if(lam>>j&1)z^=L[ref][u];
     while(z){U p0=high(z);z^=Z(1)<<p0;K[p0]|=1u<<u;}
    }
    for(U k:K)if(k)H.put(k);
   }
   std::vector<U> basis;
   for(U j=0;j<dj;j++)if(!H.B[j]){
    U x=1u<<j;
    for(U q=0;q<dj;q++)if(H.B[q]&&pc(U(H.B[q])&x)%2)x|=1u<<q;
    basis.push_back(x);
   }
   if(!lam){for(U x:basis)Pools[0].push_back(dy(x));continue;}
   E A;std::vector<std::pair<Z,U>> G;
   for(U x:basis){
    Z z=0;for(U s=x;s;s&=s-1)z^=L[ref][__builtin_ctz(s)];
    if(z&&A.put(z))G.push_back({z,x});
   }
   if(G.size()>20||gradealloc+(1ull<<G.size())>cap){
    std::cout<<"CAP "<<c.id<<" "<<flip<<" "<<b<<" "<<lam<<" "<<G.size()<<" "<<gradealloc<<"\n";return 2;
   }
   gradealloc+=1ull<<G.size();
   for(U g=1;g<(1u<<G.size());g++){
    Z z=0;U u=0;for(U s=g;s;s&=s-1){auto [t,y]=G[__builtin_ctz(s)];z^=t;u^=y;}
    assert(z&&u);Pools[z].push_back(dy(u));pairs++;
   }
  }
 }
 E G;for(Z u:Pools[0])G.put(u);
 auto emit=[&](const char*tag,unsigned num,std::vector<Z>const&P){
  std::cout<<tag<<" "<<c.id<<" "<<flip<<" "<<num<<" "<<dj<<" "<<P.size();
  for(Z x:P)std::cout<<" "<<(uint64_t)(x>>64)<<" "<<(uint64_t)x;
  std::cout<<"\n";
 };
 if(c.id==9||c.expected==79)emit("PURE",0,Pools[0]);
 U labels=0,maxc=0;bool pure=false;
 for(auto &[grade,A]:Pools){
  E W=G;for(Z v:A)W.put(v);
  U z=0;for(Z y:Target)z+=!W.rem(y);maxc=std::max(maxc,z);
  if(z==Target.size()){labels++;if(!grade)pure=true;else if(c.id==9)emit("PASS",labels,A);}
 }
 if(c.expected==79&&dj==15){
  std::vector<Z> L;for(auto &[g,P]:Pools)if(g)L.push_back(g);
  for(U i=0;i<L.size();i++)for(U j=i+1;j<L.size();j++)P2[key2(L[i],L[j])];
  U planes=0,pass=0,maxh=0;
  for(auto &[H,A]:P2){
   E W=G;auto X=A;
   for(Z g:{H.first,H.second,H.first^H.second}){
    auto r=Pools.find(g);if(r!=Pools.end())X.insert(X.end(),r->second.begin(),r->second.end());
   }
   for(Z z:X)W.put(z);
   U c0=0;for(Z t:Target)c0+=!W.rem(t);maxh=std::max(maxh,c0);++planes;
   if(c0==Target.size()){pass++;emit("PASS2",pass,X);}
  }
  std::cout<<"RANK2 "<<c.id<<" "<<flip<<" "<<planes<<" "<<pass<<" "<<maxh<<" "<<gradealloc2<<"\n";
 }
 std::cout<<"CASE "<<c.id<<" "<<flip<<" "<<di<<" "<<dj<<" "<<p<<" "<<Pools.size()<<" "<<pairs<<" "<<Pools[0].size()<<" "<<labels<<" "<<maxc<<" "<<pure<<" "<<gradealloc<<"\n"<<std::flush;
 return labels?1:0;
}
int main(int argc,char**argv){
 U cap=argc>1?atoi(argv[1]):10000000;
 unsigned n;std::cin>>n;
 for(U i=0;i<n;i++){
  Case c;U N;std::cin>>c.id>>c.di>>c.dj>>c.p>>c.expected>>N;c.T.resize(N);for(auto&t:c.T)for(auto&x:t)std::cin>>x;
  if(c.expected==79){bool f=c.di<c.dj;run(c,f,cap);run(c,!f,cap);}
 }
}
