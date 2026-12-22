#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
struct D {uint64_t a,b;uint32_t x,y,u;bool operator<(const D& d)const{return a!=d.a?a<d.a:b<d.b;}};
struct G {uint16_t non[10]{};uint16_t groups[10]{};unsigned len=0;};
using Basis=std::array<uint32_t,20>;
bool add(Basis& B,uint32_t u){
 while(u){unsigned j=31-__builtin_clz(u);if(B[j])u^=B[j];else{B[j]=u;return true;}}
 return false;
}
bool contains(const Basis&B,uint32_t u){
 while(u){unsigned j=31-__builtin_clz(u);if(B[j])u^=B[j];else return false;}
 return true;
}
unsigned proj(const G&g,unsigned v){
 unsigned o=0;for(unsigned i=0;i<g.len;++i)if(std::popcount((unsigned)g.groups[i]&v)&1)o|=1u<<i;return o;
}
unsigned lane(unsigned x,int n,int l){
 unsigned y=0;
 for(int pos=0;pos<2*n;++pos){int k=(pos/2)*2+l+(pos%2)*2*n;if(x>>k&1u)y|=1u<<pos;}
 return y;
}
int main(int argc,char**argv){
 int n=std::stoi(argv[1]);assert(n<=5);unsigned N=1u<<(2*n);
 std::vector<D> all;all.reserve((N-1)*(N-1));
 for(unsigned a=1;a<N;++a)for(unsigned b=1;b<N;++b){
  uint64_t out[2]{};uint32_t in=0;
  for(unsigned i=0;i<2*n;++i)if(a>>i&1){
   for(unsigned j=0;j<2*n;++j)if(b>>j&1){
    unsigned k=i*(2*n)+j,m=i/2,l=i%2;
    if(j==i)in^=1u<<(2*m+l);
    else if(j==2*((m+1)%n)+l)in^=1u<<(2*n+2*m+l);
    else out[k/64]^=1ull<<(k%64);
   }
  }
  all.push_back({out[0],out[1],a,b,in});
 }
 std::sort(all.begin(),all.end());
 std::vector<G> gg;std::unordered_map<uint64_t,bool> cache;
 for(unsigned links=0;links<N;++links){
  std::array<int,10> roots{};
  for(int i=0;i<2*n;++i)roots[i]=i;
  for(int i=0;i<2*n;++i)if(links>>i&1u){
   int l=roots[i],r=roots[(i+1)%(2*n)];
   if(l!=r)for(int j=0;j<2*n;++j)if(roots[j]==r)roots[j]=l;
  }
  std::vector<uint16_t> g;
  for(int i=0;i<2*n;++i){
   uint16_t x=0;for(int j=0;j<2*n;++j)if(roots[j]==i)x|=1u<<j;
   if(x)g.push_back(x);
  }
  std::sort(g.begin(),g.end());
  for(unsigned s=1;s<(1u<<g.size());++s){
   G G1;uint64_t key=0;
   for(unsigned j=0;j<g.size();++j)if(s>>j&1u){
    unsigned mark=G1.len+1;
    G1.groups[G1.len++]=g[j];
    for(int k=0;k<2*n;++k)if(g[j]>>k&1u){key|=(uint64_t)mark<<(4*k);G1.non[k]=1u<<(mark-1);}
   }
   if(!cache.contains(key)){cache[key]=1;gg.push_back(G1);}
  }
 }
 std::vector<std::vector<unsigned>> filt(N);
 for(unsigned touched=0;touched<N;++touched)for(unsigned j=0;j<gg.size();++j){
  bool yes=1;for(unsigned k=0;k<gg[j].len;++k)if(!(gg[j].groups[k]&touched)){yes=0;break;}
  if(yes)filt[touched].push_back(j);
 }
 uint64_t buckets=0,configs=0,full_pass=0,subsets=0,witnesses=0;
 for(unsigned i=0,j;i<all.size();i=j){
  for(j=i+1;j<all.size()&&all[i].a==all[j].a&&all[i].b==all[j].b;++j){}
  if(!all[i].a&&!all[i].b)continue;
  unsigned len=j-i;if(len<3)continue;
  ++buckets;unsigned touched=0;for(unsigned k=i;k<j;++k)touched|=all[i].u^all[k].u;
  std::vector<unsigned> X,Y;for(unsigned k=i;k<j;++k){X.push_back(lane(all[k].u,n,0));Y.push_back(lane(all[k].u,n,1));}
  for(unsigned ar:filt[lane(touched,n,0)])for(unsigned br:filt[lane(touched,n,1)]){
   const G&A=gg[ar],&B=gg[br];unsigned c=A.len+B.len;
   if(c<4||c>2*(len-1))continue;
   ++configs;unsigned rs=0;Basis SB{};
   for(int e=0;e<2*n;++e)rs+=add(SB,A.non[e] | (B.non[e]<<A.len));
   if(rs>len-1||rs>c-2)continue;
   std::vector<unsigned> P;
   for(unsigned k=0;k<len;++k)P.push_back(proj(A,X[k]) | (proj(B,Y[k])<<A.len));
   Basis L{};
   for(unsigned k=1;k<P.size();++k)add(L,P[k]^P[0]);
   bool yes=1;for(auto u:SB)if(!contains(L,u)){yes=0;break;}
   if(!yes)continue;
   ++full_pass;
   if(argc>2&&full_pass<=4){
    std::cout<<"DEBUG c="<<c<<" rs="<<rs<<" len="<<len<<" touched="<<touched<<" Groups ";
    for(unsigned u=0;u<A.len;++u)std::cout<<A.groups[u]<<",";
    std::cout<<" | ";
    for(unsigned u=0;u<B.len;++u)std::cout<<B.groups[u]<<",";
    std::cout<<" pts "; for(auto p:P)std::cout<<p<<",";
    std::cout<<" e ";for(unsigned z=i;z<j;++z)std::cout<<all[z].x<<":"<<all[z].y<<":"<<all[z].u<<",";
    std::cout<<"\n";
   }
   for(unsigned s=1;s<(1u<<len);++s){
    unsigned pc=std::popcount(s);
    if(pc<=rs||pc>=c)continue;
    ++subsets;
    L={};unsigned start=std::countr_zero(s);
    for(unsigned k=start+1;k<len;++k)if(s>>k&1u)add(L,P[k]^P[start]);
    yes=1;for(auto u:SB)if(!contains(L,u)){yes=0;break;}
    if(yes){
     std::cout<<"witness n="<<n<<" ray="<<all[i].a<<","<<all[i].b<<" len="<<len
         <<" small="<<(4*n-c+pc)<<" c="<<c<<" k="<<pc<<"\n";
     ++witnesses;
    }
   }
  }
 }
 std::cout<<"DONE n="<<n<<" bases="<<gg.size()<<" rays="<<buckets<<" configs="<<configs
  <<" fullpass="<<full_pass<<" subsets="<<subsets<<" witnesses="<<witnesses<<"\n";
}
