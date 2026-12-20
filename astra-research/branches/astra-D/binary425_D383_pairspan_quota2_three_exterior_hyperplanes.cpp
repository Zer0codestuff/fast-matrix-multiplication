#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using U=uint64_t;
struct E{array<U,33> p{};int r=0;void ins(U u){while(u){int j=63-__builtin_clzll(u);if(p[j])u^=p[j];else{p[j]=u;++r;return;}}}U rem(U u)const{for(int j=32;j>=0;j--)if(u>>j&1)u^=p[j];return u;}};
int main(int argc,char**argv){
 const int threshold=argc>1?atoi(argv[1]):29;assert(threshold>=1&&threshold<=30);
 int n,m,c;cin>>n>>m>>c;assert(n==20&&m<63);
 vector<U>X(n),V(m);vector<unsigned>Q(m);for(auto&u:X)cin>>u;for(int i=0;i<m;i++)cin>>V[i]>>Q[i];
 const int cap=m-threshold;array<U,8192>M{};vector<int>A;
 for(int f=1;f<8192;f++){
  U z=0;for(int j=0;j<m;j++)if(__builtin_parity(unsigned(f)&Q[j]))z|=1ull<<j;M[f]=z;
  if(__builtin_popcountll(z)<=cap)A.push_back(f);
 }
 cout<<"CANDIDATE_FORMS "<<A.size()<<" support-cap "<<cap<<endl;
 const U all=(1ull<<m)-1;
 uint64_t pairs=0,spaces=0,basis29=0;array<uint64_t,31>hist{};
 for(size_t a=0;a<A.size();a++)for(size_t b=a+1;b<A.size();b++){
  const int f=A[a],g=A[b];if((f^g)<g)continue;const U B=M[f]|M[g];if(__builtin_popcountll(B)>cap)continue;++pairs;
  for(size_t d=b+1;d<A.size();d++){
   const int h=A[d];if(h<=(f^g))continue; // exclude the whole first plane and its smaller representatives
   if((h^f)<h||(h^g)<h||(h^f^g)<h)continue;
   const U F=B|M[h];if(__builtin_popcountll(F)>cap)continue;++spaces;
   E P;for(U Z=all^F;Z;Z&=Z-1)P.ins(V[__builtin_ctzll(Z)]);
   assert(P.r<=30);++hist[P.r];if(P.r<threshold)continue;
   auto R=P;for(U x:X)R.ins(x);assert(R.r<=30&&R.r>P.r);
   ++basis29;cout<<"HIT "<<f<<' '<<g<<' '<<h<<' '<<(all^F)<<' '<<P.r<<' '<<R.r-P.r<<'\n';
  }
 }
 cout<<"SUMMARY pairs "<<pairs<<" spaces "<<spaces<<" basis29 "<<basis29<<endl;
 for(int r=0;r<=30;r++)if(hist[r])cout<<r<<' '<<hist[r]<<'\n';
}
