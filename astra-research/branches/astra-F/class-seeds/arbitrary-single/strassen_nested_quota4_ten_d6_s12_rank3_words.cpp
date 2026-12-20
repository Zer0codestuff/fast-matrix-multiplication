#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 unsigned get(unsigned x) const {unsigned y=0;while(x){unsigned i=31-__builtin_clz(x);assert(A[i]);x^=A[i];y^=T[i];}return y;}
};
U dy(unsigned a,unsigned b){U z=0;for(;a;a&=a-1)z|=b<<(4*__builtin_ctz(a));return z;}
using Blocks=std::array<U,7>;
struct Geom {unsigned id,weight;W pending,orig;Blocks f;std::array<unsigned,7>order;std::array<std::vector<W>,7> lut;};
int main(int argc,char **argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);assert(argc==3);
 std::array<unsigned,7>C;for(auto &u:C){unsigned a,b;std::cin>>a>>b>>u;}
 unsigned ng;std::cin>>ng;assert(ng==36);
 std::array<std::array<unsigned,7>,36>E;
 std::array<std::array<U,128>,36>M{};
 std::array<U,65536>I{};std::vector<U> V;
 for(unsigned g=0;g<ng;g++){
  std::array<U,7>D;
  for(unsigned j=0;j<7;j++){unsigned a,b;std::cin>>a>>b>>E[g][j];D[j]=dy(a,b);}
  for(unsigned q=1;q<128;q++) M[g][q]=M[g][q&(q-1)]^D[__builtin_ctz(q)];
  for(U x:M[g])if(!I[x]){I[x]=V.size()+1;V.push_back(x);}
 }
 std::vector<Geom>S;unsigned id,w;W z;Blocks f;
 while(std::cin>>id>>w>>z){
  for(U &u:f)std::cin>>u;
  Geom Y{id,w,z,z,f};
  Lin B;std::array<std::vector<unsigned>,7> cols;
  for(unsigned e=0;e<7;e++)for(unsigned s=f[e];s;s&=s-1)B.add(dy(C[e],__builtin_ctz(s)),1u<<B.r);
  assert(B.r==6);
  for(unsigned e=0;e<7;e++)for(unsigned s=f[e];s;s&=s-1)cols[e].push_back(B.get(dy(C[e],__builtin_ctz(s))));
  for(unsigned e=0;e<7;e++){
   Y.order[e]=e;Y.lut[e].resize(V.size()+1);std::array<W,128> eval{};
   for(unsigned p=1;p<64;p++){
    unsigned v=0;for(unsigned j=0;j<cols[e].size();j++)v|=(__builtin_popcount(p&cols[e][j])&1)<<j;
    eval[v]|=W(1)<<p;
   }
   for(unsigned g=0;g<ng;g++){
    std::vector<unsigned> pick;
    for(unsigned s=f[e];s;s&=s-1){
     const unsigned b=__builtin_ctz(s);unsigned j=0;while(j<7&&E[g][j]!=b)++j;
     pick.push_back(j);
    }
    if(std::find(pick.begin(),pick.end(),7)!=pick.end())continue;
    for(unsigned q=0;q<128;q++){unsigned v=0;for(unsigned j=0;j<pick.size();j++)v|=(q>>pick[j]&1)<<j;Y.lut[e][I[M[g][q]]]|=eval[v];}
   }
  }
  std::sort(Y.order.begin(),Y.order.end(),[&](unsigned a,unsigned b){
   unsigned x=0,y=0;for(W v:Y.lut[a])x+=__builtin_popcountll(v);for(W v:Y.lut[b])y+=__builtin_popcountll(v);return x<y;
  });
  S.push_back(std::move(Y));
 }
 W cases=0,accepted=0;
 for(unsigned j=1;j<=2;j++){
  std::ifstream R(argv[j]);Blocks x;W n=0,r=0;
  while(R>>x[0]>>x[1]>>x[2]>>x[3]>>x[4]>>x[5]>>x[6]){
   ++n;unsigned local=0;
   for(U &u:x){assert(I[u]);u=I[u];}
   for(auto &Y:S){W h=Y.pending;if(!h)continue;++cases;
    for(unsigned e:Y.order){h&=Y.lut[e][x[e]];if(!h)break;}
    if(h){Y.pending^=h;r+=__builtin_popcountll(h);++local;}
   }
   accepted+=!!local;
  }
  std::cerr<<argv[j]<<" scanned "<<n<<" new geometry/words "<<r<<'\n';
  assert(n==(j==1?8292240:2510964));
 }
 for(const auto &Y:S)std::cout<<Y.id<<' '<<Y.weight<<' '<<Y.orig<<' '<<(Y.orig^Y.pending)<<'\n';
 std::cerr<<"geometry intersections "<<cases<<" at least one new word "<<accepted<<'\n';
}
