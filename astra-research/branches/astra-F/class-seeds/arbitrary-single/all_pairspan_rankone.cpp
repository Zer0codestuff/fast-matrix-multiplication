#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
using U=uint64_t;
int main(int argc,char**argv){
 if(argc!=2)return 1;
 std::ifstream in(argv[1],std::ios::binary);
 U T[16][16]{},V[16]{};in.read(reinterpret_cast<char*>(&T),sizeof T);if(!in)return 2;
 unsigned candidates=0;
 for(unsigned i=1;i<65536;i++){
  unsigned b=__builtin_ctz(i),a=i^(i>>1);U P[64]{};unsigned rep[64]{},ns[16]{},nv=0;
  for(unsigned j=0;j<16;j++){
   V[j]^=T[b][j];U x=V[j];unsigned z=1u<<j;
   while(x){
    int h=63-__builtin_clzll(x);
    if(!P[h]){P[h]=x;rep[h]=z;break;}
    x^=P[h];z^=rep[h];
   }
   if(!x)ns[nv++]=z;
  }
  for(unsigned q=1;q<(1u<<nv);q++){
   unsigned v=0;for(unsigned r=q;r;r&=r-1)v^=ns[__builtin_ctz(r)];
   ++candidates;std::cout<<a<<" "<<v<<"\n";
  }
 }
 std::cout<<"checked 65535 projected_nonzero "<<candidates<<"\n";
}
