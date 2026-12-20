// Necessary four-fiber affine-incidence check for quotient4,k8 with relaxed projection rank2.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<unsigned,16>P{},C{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;C[t]=y;++r;return true;}x^=P[t];y^=C[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){x^=P[z];y^=C[z];}return {x,y};}
};
unsigned mat(unsigned a,unsigned b){unsigned x=0;for(unsigned i=0;i<4;i++)if(a>>i&1)x|=b<<(4*i);return x;}
std::array<std::array<U,65536>,36> res{};
std::array<std::array<unsigned char,65536>,36> word{};
std::array<std::array<unsigned,7>,36> out;
struct Orient{std::array<unsigned,3>I;std::unordered_map<W,unsigned>D;};
struct Bucket{U orig=0;std::array<U,9>P{};unsigned rank=0;
 void add(unsigned x){if(!orig){orig=x|512;return;}x^=orig&511;while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;++rank;return;}x^=P[t];}}
};
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3)return 1;
 std::array<unsigned,7>C;
 for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;C[i]=c;}
 unsigned n;std::cin>>n;if(n!=36)return 2;
 for(unsigned g=0;g<n;g++){
  Lin S;
  for(unsigned j=0;j<7;j++){
   unsigned a,b,c;std::cin>>a>>b>>c;out[g][j]=c;
   if(!S.add(mat(a,b),1<<j))return 3;
  }
  for(unsigned x=0;x<65536;x++){const auto [r,v]=S.get(x);res[g][x]=r;word[g][x]=v;}
 }
 std::vector<Orient> Lines;
 for(unsigned i=0;i<7;i++)for(unsigned j=i+1;j<7;j++)for(unsigned k=j+1;k<7;k++)if((C[i]^C[j]^C[k])==0)Lines.push_back({{i,j,k},{}});
 std::ifstream A(argv[1]);std::array<U,7>X;W all=0;
 while(A>>X[0]>>X[1]>>X[2]>>X[3]>>X[4]>>X[5]>>X[6]){
  ++all;
  for(auto &L:Lines){auto [a,b,c]=L.I;const W z=W(X[a])|(W(X[b])<<16)|(W(X[c])<<32);++L.D[z];}
 }
 std::cerr<<"rank2 in W* "<<all<<" projected triples";for(auto &L:Lines)std::cerr<<' '<<L.D.size();std::cerr<<'\n';
 Lin Code;
 for(unsigned z=0;z<4;z++){
  unsigned x=0;
  for(unsigned i=0;i<3;i++)for(unsigned j=0;j<3;j++)
   if(((i+1)>>(z/2)&1)&&((j+1)>>(z%2)&1))x|=1<<(3*i+j);
  if(!Code.add(x))return 5;
 }
 std::array<U,512> coset;for(unsigned x=0;x<512;x++)coset[x]=Code.get(x).first;
 std::ifstream I(argv[2]);unsigned a,b,c,p,q,r,h,f,g,j,orb;W cases=0;std::array<W,5>hi{};
 while(I>>a>>b>>c>>p>>q>>r>>h>>f>>g>>j>>orb){
  if(h!=9)return 6;
  std::array<unsigned,3>E{p,q,r},G{f,g,j};
  std::array<std::array<unsigned char,128>,3> pack;
  for(unsigned i=0;i<3;i++){
   unsigned z[3];
   for(unsigned k=0;k<3;k++){
    z[k]=0;while(z[k]<7&&out[G[i]][z[k]]!=E[k])++z[k];if(z[k]==7)return 7;
   }
   for(unsigned x=0;x<128;x++){unsigned u=0;for(unsigned j=0;j<3;j++)u|=((x>>z[j])&1)<<j;pack[i][x]=u;}
  }
  auto it=std::find_if(Lines.begin(),Lines.end(),[&](const auto&L){return L.I==std::array<unsigned,3>{a,b,c};});
  if(it==Lines.end())return 8;
  std::unordered_map<W,Bucket>B;B.reserve(it->D.size());
  for(auto [z,count]:it->D){
   W R=0;unsigned v=0;
   for(unsigned e=0;e<3;e++){unsigned u=(z>>(16*e))&65535;R|=W(res[G[e]][u])<<(16*e);v|=unsigned(pack[e][word[G[e]][u]])<<(3*e);}
   R|=W(coset[v])<<48;B[R].add(v);
  }
  unsigned mx=0,hard=0;
  for(auto &[u,S]:B){mx=std::max(mx,S.rank);hard+=S.rank>=3;}
  hi[mx]+=orb;cases+=orb;
  std::cout<<a<<' '<<b<<' '<<c<<' '<<p<<' '<<q<<' '<<r<<' '<<f<<' '<<g<<' '<<j<<' '<<orb<<' '<<mx<<' '<<hard<<' '<<B.size()<<'\n'<<std::flush;
 }
 std::cerr<<"cases "<<cases<<" maximal affine ranks";for(unsigned i=0;i<5;i++)std::cerr<<' '<<i<<':'<<hi[i];std::cerr<<'\n';
}
