#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
#include <gmpxx.h>
using I=mpz_class; using J=mpz_class;
constexpr int M0=9; constexpr int BASE=3; constexpr int SCALE=1088640; // 3*9!
struct Ent {int u,v,mask; long c;};
static int pop(int x) {return __builtin_popcount(static_cast<unsigned>(x));}
static int fall(int t,int q){int a=1;for(int u=0;u<q;u++)a*=t-u;return a;}
static uint32_t canon(const std::array<int,6>& U,int& b){
 int v[BASE+M0]={}; uint32_t x=0; b=0;
 for(int i=0;i<6;i++){
  if(U[i]==31){x|=uint32_t(31)<<(5*i);continue;}
  const int c=U[i]&1, h=U[i]>>1;
  int t=h;
  if(h>=BASE){if(!v[h])v[h]=BASE+(b++);t=v[h];}
  x|=static_cast<uint32_t>(2*t+c)<<(5*i);
 }
 return x;
}
int main(){
 int d,n; long g; if(!(std::cin>>d>>g>>n))return 1;
 assert(d>=11&&n>0&&g>0);int m=d-2;
 std::unordered_map<uint32_t,I> C; C.reserve(500000);
 uint64_t products=0; J height=0;
 for(int t=0;t<n;t++){
  int s,active; std::cin>>s>>active;assert(s==1||s==3);int a=pop(active);
  std::array<std::vector<Ent>,3> E;J upper=1;
  for(int j=0;j<3;j++){
   int z;std::cin>>z;long v=0;
   for(int i=0;i<z;i++){
    int u,w;long c;std::cin>>u>>w>>c;
    int h=u>>1,k=w>>1,mask=(h<BASE||u==31?0:1<<(h-BASE))|(k<BASE||w==31?0:1<<(k-BASE));
    E[j].push_back({u,w,mask&~active,c});
    v=std::max(v,std::labs(c));
   }
   upper*=J(v)*z;
  }
  I fac[7][7]={};J wmax=0;
  for(int q=0;q<7;q++)for(int b=0;b<=6;b++){
   int e=a+q-b;
   if(e<0||M0-a<q)continue;
   int den=s*fall(M0-a,q);assert(SCALE%den==0);
   I w=SCALE/den;for(int i=0;i<e;i++)w*=m-b-i;
   fac[q][b]=w;
   if(J(w)>wmax)wmax=J(w);
  }
  height+=upper*wmax;
  assert(height>0);
  for(auto u:E[0])for(auto v:E[1]){
   I mul=I(u.c)*v.c;int mask=u.mask|v.mask;
   for(auto w:E[2]){
    int b;uint32_t key=canon({u.u,u.v,v.u,v.v,w.u,w.v},b);
    int q=pop(mask|w.mask);assert(q<7&&a+q>=b);
    C[key]+=fac[q][b]*mul*w.c;
   }
  }
  products+=E[0].size()*E[1].size()*E[2].size();
 }
 std::vector<int> valid;for(int i=0;i<2*(BASE+M0);i++)if(i!=5)valid.push_back(i); // extra lower row missing
 I unit=I(g)*g*g*SCALE;std::unordered_map<uint32_t,I> R;
 for(int i:valid)for(int j:valid)for(int k:valid){int q;R[canon({i,j,j,k,k,i},q)]=unit;}
 int failures=0;auto off=C.size();
 for(auto& [key,v]:C){
  auto w=R.find(key);I u=w==R.end()?I(0):w->second;
  if(v!=u){failures++;if(failures<=3)std::cerr<<"mismatch "<<key<<" got "<<v<<" expected "<<u<<"\n";}
  if(w!=R.end())R.erase(w);
 }
 failures+=R.size();
 std::cout<<"{\"d\":"<<d<<",\"N\":"<<2*d+1<<",\"template_ordinary\":"<<M0<<",\"term_orbits\":"<<n<<",\"coefficient_orbits\":"<<off<<",\"nonzero_summand_entries\":"<<products<<",\"bound_bits\":"<<mpz_sizeinbase(height.get_mpz_t(),2)<<",\"violations\":"<<failures<<"}\n";
 return failures?2:0;
}
