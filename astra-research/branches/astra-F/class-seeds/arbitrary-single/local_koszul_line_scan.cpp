#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=uint64_t;
struct V {
 std::array<U,24> x{};
 inline void insert(unsigned offset,unsigned val){
  if(!val)return;
  unsigned w=offset>>6,b=offset&63;
  x[w]^=U(val)<<b;
  if(b>54)x[w+1]^=U(val)>>(64-b);
 }
};
struct Scan {
 unsigned ra,rb,rc,n,p,den,cut,terms;
 std::vector<std::array<unsigned,3>> X;
 std::array<int,512> idx{};
 std::vector<unsigned> P;
 std::vector<std::vector<std::array<unsigned,2>>> Z;
 unsigned size;
 unsigned choose(unsigned n,unsigned p){
  unsigned v=1;for(unsigned i=1;i<=p;i++)v=v*(n-i+1)/i;return v;
 }
 void setup(){
  if(ra<2||ra>10||rb>10||rc>10)std::abort();
  idx.fill(-1);n=ra-1;p=(n-1)/2;den=choose(n-1,p);
  for(unsigned u=0,q=0;u<(1u<<n);u++)if(__builtin_popcount(u)==int(p+1))idx[u]=q++;
  for(unsigned u=0;u<(1u<<n);u++)if(__builtin_popcount(u)==int(p))P.push_back(u);
  for(unsigned u:P){
   std::vector<std::array<unsigned,2>> A;
   for(unsigned h=0;h<n;h++)if(!(u>>h&1))A.push_back({h,unsigned(idx[u|(1u<<h)])*rc});
   Z.push_back(A);
  }
  size=choose(n,p+1)*rc; cut*=den;
  if((size+63)/64>=24)std::abort();
 }
 unsigned run(unsigned v,bool exact){
  unsigned k=31-__builtin_clz(v),w=(1u<<k)-1;
  unsigned E[10][10]={};
  for(auto[t,b,c]:X){
   if(t>>k&1)t^=v;
   t=(t&w)|((t>>(k+1))<<k);
   while(b){unsigned j=__builtin_ctz(b);b^=1u<<j;
    unsigned a=t;
    while(a){unsigned h=__builtin_ctz(a);a^=1u<<h;E[j][h]^=c;}
   }
  }
  std::array<V,2304> basis;
  std::array<bool,2304> has{};
  unsigned rank=0,L=(size+63)/64;
  for(unsigned j=0;j<rb;j++)for(const auto&A:Z){
   V v;
   for(auto [h,s]:A)v.insert(s,E[j][h]);
   int end=int(L)-1;
   while(end>=0){
    U u=v.x[end];if(!u){--end;continue;}
    const unsigned i=64*end+63-__builtin_clzll(u);
    if(!has[i]){
     if(!exact && ++rank>cut)return rank;
     if(exact)++rank;
     has[i]=true;basis[i]=v;break;
    }
    const auto& row=basis[i].x;
    for(int k=0;k<=end;k++)v.x[k]^=row[k];
   }
  }
  return rank;
 }
};
int main(int argc,char**argv){
 if(argc!=6)return 1;
 Scan S;
 S.ra=std::stoul(argv[1]);S.rb=std::stoul(argv[2]);S.rc=std::stoul(argv[3]);
 S.cut=std::stoul(argv[4]);unsigned stop=std::stoul(argv[5]);bool exact=stop==0;
 std::cin>>S.terms;S.X.resize(S.terms);
 for(auto &t:S.X)for(auto &u:t)std::cin>>u;
 S.setup();
 unsigned found=0,distinct=1;
 for(unsigned u=1;u<(1u<<S.ra);u++){
    unsigned r=S.run(u,exact);
    std::cout<<u<<" "<<r<<"\n";
    if(!exact&&r<=S.cut && ++found>=stop){std::cout<<"stopped "<<found<<"\n";return 0;}
 }
 std::cout<<"complete "<<S.den<<" "<<S.cut<<" "<<found<<"\n";
}
