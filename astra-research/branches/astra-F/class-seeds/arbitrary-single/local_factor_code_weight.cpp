#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
static unsigned len;
static unsigned W[16]{};
static std::unordered_map<uint64_t,uint64_t> D;
void main_go(unsigned v,unsigned left){
 if(v==16){
  if(left)return;
  unsigned n[16]{};
  for(unsigned i=1;i<16;i++){
   // Full parity-check rank four and no identically zero coordinate
   // of the factor code require every nonzero dual word weight >=2.
   if(W[i]<=1)return;
   ++n[W[i]];
  }
  uint64_t z=0;
  for(unsigned j=0;j<=len;j++)z|=uint64_t(n[j])<<(4*j);
  ++D[z];return;
 }
 if(v==15){
  for(unsigned i=1;i<16;i++)if(__builtin_popcount(i&v)&1)W[i]+=left;
  main_go(16,0);
  for(unsigned i=1;i<16;i++)if(__builtin_popcount(i&v)&1)W[i]-=left;
  return;
 }
 for(unsigned i=0;i<=left;i++){
  main_go(v+1,left-i);
  for(unsigned j=1;j<16;j++)if(__builtin_popcount(v&j)&1)++W[j];
 }
 for(unsigned j=1;j<16;j++)if(__builtin_popcount(v&j)&1)W[j]-=left+1;
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 len=std::stoul(argv[1]);if(len<5||len>15)return 2;
 main_go(0,len);
 std::vector<std::pair<uint64_t,uint64_t>> X(D.begin(),D.end());std::sort(X.begin(),X.end());
 uint64_t s=0;
 for(auto[z,n]:X){std::cout<<n;for(unsigned i=0;i<=len;i++)std::cout<<" "<<(z>>(4*i)&15);std::cout<<"\n";s+=n;}
 std::cerr<<X.size()<<" spectra, "<<s<<" eligible dual multisets\n";
}
