#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using U=std::uint64_t;
struct Hist{
 unsigned n[16]{};
 U key()const{U z=0;for(unsigned j=0;j<16;j++)z|=U(n[j])<<(4*j);return z;}
};
unsigned wgt[16]{},N[16]{},len;
std::unordered_set<U> pass,seen;
std::vector<std::array<unsigned,16>> GL;
U nt=0,admissible=0;
void scan(unsigned k,unsigned left){
 if(k==16){
  if(left)return;
  Hist h;
  for(unsigned j=1;j<16;j++){
   if(wgt[j]<=1)return;
   ++h.n[wgt[j]];
  }
  if(!pass.count(h.key()))return;
  ++admissible;
  Hist v;
  for(unsigned j=0;j<16;j++)v.n[j]=N[j];
  if(seen.count(v.key()))return;
  for(const auto&A:GL){
    Hist u;
    for(unsigned j=0;j<16;j++)u.n[A[j]]=N[j];
    seen.insert(u.key());
  }
  ++nt;
  for(unsigned j=0;j<16;j++)std::cout<<N[j]<<(j==15?'\n':' ');
  return;
 }
 if(k==15){
  N[k]=left;
  for(unsigned j=1;j<16;j++)if(__builtin_popcount(j&k)&1)wgt[j]+=left;
  scan(16,0);
  for(unsigned j=1;j<16;j++)if(__builtin_popcount(j&k)&1)wgt[j]-=left;
  return;
 }
 for(unsigned i=0;i<=left;i++){
  N[k]=i;scan(k+1,left-i);
  for(unsigned j=1;j<16;j++)if(__builtin_popcount(j&k)&1)++wgt[j];
 }
 for(unsigned j=1;j<16;j++)if(__builtin_popcount(j&k)&1)wgt[j]-=left+1;
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 len=std::stoul(argv[1]);if(len<5||len>15)return 2;
 for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++)if(a!=b)
 for(unsigned c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))
 for(unsigned d=1;d<16;d++)if(d!=a&&d!=b&&d!=c&&d!=(a^b)&&d!=(a^c)&&d!=(b^c)&&d!=(a^b^c)){
   std::array<unsigned,16> x;
   for(unsigned u=0;u<16;u++)x[u]=((u&1)?a:0)^((u&2)?b:0)^((u&4)?c:0)^((u&8)?d:0);
   GL.push_back(x);
 }
 if(GL.size()!=20160)return 3;
 Hist h;unsigned x;
 while(std::cin>>x){
  h.n[0]=x;
  for(unsigned j=1;j<=len;j++)std::cin>>h.n[j];
  pass.insert(h.key());
 }
 scan(0,len);
 if(admissible!=seen.size())return 4;
 std::cerr<<nt<<" GL4 orbits, "<<admissible<<" multisets\n";
}
