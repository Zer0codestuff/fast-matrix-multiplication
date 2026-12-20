// Rank-three correction atlas through a prescribed dyad, using exact outer contraction profiles.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<unsigned,16>P{};unsigned r=0;bool add(unsigned x){while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;++r;return true;}x^=P[t];}return false;}};
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
unsigned apply(unsigned M,unsigned s){unsigned y=0;for(unsigned i=0;i<3;i++)if(s>>i&1)y^=(M>>(4*i))&15;return y;}
unsigned contraction(unsigned A,unsigned B){return mat(A&15,B&15)^mat((A>>4)&15,(B>>4)&15)^mat(A>>8,B>>8);}
struct Profile {
 unsigned s,t;
 std::vector<unsigned>L,R;
 std::array<std::array<uint32_t,16>,8> LD{},RD{};
 std::array<std::array<unsigned char,32>,16> C{};
};
std::array<int,65536> native;
std::array<W,65536> member;
using Leaf=std::array<U,7>;
using Site=std::array<unsigned,4>;
bool independent(const Site&A,unsigned d){Lin S;for(auto u:A)S.add(u);return S.r==d;}
template<typename F> void map4(const std::array<uint32_t,4>& M,F&& f){
 for(unsigned a=M[0];a;a&=a-1)for(unsigned b=M[1];b;b&=b-1)for(unsigned c=M[2];c;c&=c-1)for(unsigned d=M[3];d;d&=d-1)f(Site{unsigned(__builtin_ctz(a)),unsigned(__builtin_ctz(b)),unsigned(__builtin_ctz(c)),unsigned(__builtin_ctz(d))});
}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=6)return 1;
 std::array<U,7>outer;
 for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;outer[i]=mat(a,b);}
 native.fill(-1);
 for(unsigned v=0;v<128;v++){
  U x=0;for(unsigned i=0;i<7;i++)if(v>>i&1)x^=outer[i];
  if(native[x]>=0)return 5;native[x]=v;
 }
 unsigned n;std::cin>>n;if(n!=36)return 2;
 for(unsigned g=0;g<n;g++){
  std::array<U,7>B;for(auto &u:B){unsigned a,b,c;std::cin>>a>>b>>c;u=mat(a,b);}
  for(unsigned v=0;v<128;v++){U x=0;for(unsigned j=0;j<7;j++)if(v>>j&1)x^=B[j];member[x]|=W(1)<<g;}
 }
 std::vector<Profile> profiles;
 for(int k=1;k<=3;k++){
  std::ifstream I(argv[k]);std::string line,tag;
  while(std::getline(I,line)){
   std::istringstream V(line);V>>tag;if(tag!="shape")continue;
   Profile X;V>>X.s>>X.t;assert(X.s<=4&&X.t<=5);X.L.push_back(0);X.R.push_back(0);
   auto expand=[&](std::vector<unsigned>&S,unsigned d){for(unsigned j=0;j<d;j++){unsigned a;V>>a;auto prev=S;for(unsigned u:prev)S.push_back(u^a);}};
   expand(X.L,X.s);expand(X.R,X.t);
   for(unsigned d=1;d<8;d++)for(unsigned i=0;i<X.L.size();i++)X.LD[d][apply(X.L[i],d)]|=1u<<i;
   for(unsigned d=1;d<8;d++)for(unsigned i=0;i<X.R.size();i++)X.RD[d][apply(X.R[i],d)]|=1u<<i;
   for(unsigned a=0;a<X.L.size();a++)for(unsigned b=0;b<X.R.size();b++){const int k=native[contraction(X.L[a],X.R[b])];if(k<0)return 3;X.C[a][b]=k;}
   profiles.push_back(std::move(X));
  }
 }
 std::cerr<<"profile count "<<profiles.size()<<'\n';
 std::ifstream A(argv[4]);unsigned a,b;const W budget=std::stoull(argv[5]);
 while(A>>a>>b){
  W profiles_seen=0,map_attempts=0,nat=0,cost=0;bool stop=false;std::set<Leaf>S;
  std::array<unsigned,4>C,D;
  for(unsigned j=0;j<4;j++){C[j]=(a>>(4*j))&15;D[j]=(b>>(4*j))&15;}
  for(const auto&P:profiles){
   if(stop)break;
   for(unsigned d=1;d<8;d++){
    if(stop)break;
    std::array<uint32_t,4>M;bool yes=true;
    for(unsigned i=0;i<4;i++){M[i]=P.LD[d][C[i]];if(!M[i])yes=false;}
    if(!yes)continue;
    std::vector<Site> L;
    map4(M,[&](const Site&u){if(independent(u,P.s))L.push_back(u);});
    if(L.empty())continue;
    for(unsigned e=1;e<8;e++)if(__builtin_popcount(d&e)&1){
     if(stop)break;
     std::array<uint32_t,4>N;bool yes=true;
     for(unsigned j=0;j<4;j++){N[j]=P.RD[e][D[j]];if(!N[j])yes=false;}
     if(!yes)continue;
     ++profiles_seen;
     std::vector<Site> R;
     map4(N,[&](const Site&u){unsigned alive=254;for(auto j:u){unsigned Z=P.R[j];for(unsigned l=1;l<8;l++)if(apply(Z,l))alive&=~(1u<<l);}if(!alive)R.push_back(u);});
     for(const auto &u:L){
      if(stop)break;
      for(const auto &v:R){
       ++map_attempts;if(map_attempts>budget){stop=true;break;}
       Leaf X{};
       for(unsigned r=0;r<4;r++)for(unsigned s=0;s<4;s++)for(unsigned z=P.C[u[r]][v[s]];z;z&=z-1)X[__builtin_ctz(z)]|=1u<<(4*r+s);
       bool ok=true;for(U y:X)if(!member[y]){ok=false;break;}
       if(ok){++nat;S.insert(X);}
      }
     }
    }
   }
  }
  std::cerr<<"anchor "<<a<<' '<<b<<" profiles "<<profiles_seen<<" maps "<<map_attempts<<" admissible "<<nat<<" distinct "<<S.size()<<" complete "<<!stop<<'\n';
  if(!stop)for(const auto &X:S){std::cout<<a<<' '<<b;for(U y:X)std::cout<<' '<<y;std::cout<<'\n';}
 }
}
