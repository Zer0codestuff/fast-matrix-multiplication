#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using U=uint16_t;
using W=uint64_t;
struct Lin{
 std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
U dy(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
struct Row{unsigned a,b,c;};
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=2)return 1;
 std::ifstream in(argv[1]);
 struct Tpl {
  std::array<unsigned,3> xyz;
  std::array<std::vector<std::array<uint8_t,15>>,2>P;
  std::array<std::vector<W>,2> P7;
 };
 unsigned nTpl;in>>nTpl;assert(nTpl==35);
 std::vector<Tpl>T3(nTpl);
 for(auto &t:T3){
  for(unsigned &u:t.xyz)in>>u;
  for(unsigned s=0;s<2;s++){
   unsigned n;in>>n;assert(n<=64);auto &S=t.P[s];S.resize(n);
   for(auto &p:S)for(uint8_t &q:p){unsigned a;in>>a;q=a;}
   auto &K=t.P7[s];K.resize(78125);
   for(unsigned i=0;i<78125;i++){
    unsigned x=i;std::array<unsigned,7>D;
    for(unsigned j=0;j<7;j++){D[j]=x%5;x/=5;}
    for(unsigned k=0;k<n;k++){
     bool yes=true;for(unsigned j=0;j<7;j++)yes&=D[j]<=S[k][j];
     if(yes)K[i]|=W(1)<<k;
    }
   }
  }
 }
 std::array<Row,7> O;for(auto &u:O)std::cin>>u.a>>u.b>>u.c;
 unsigned n;std::cin>>n;assert(n==36);
 std::array<std::array<Row,7>,36> T;
 for(auto &g:T)for(auto &u:g)std::cin>>u.a>>u.b>>u.c;
 using Set=std::vector<U>;
 std::map<unsigned,std::vector<Set>> Cache;
 auto get=[&](unsigned mask)->const std::vector<Set>&{
  if(auto x=Cache.find(mask);x!=Cache.end())return x->second;
  unsigned r=__builtin_popcount(mask);
  std::vector<Set>S(1<<r);
  for(const auto &g:T){
   std::vector<unsigned> idx;
   for(unsigned m=mask;m;m&=m-1){
    const auto p=__builtin_ctz(m);
    unsigned j=0;while(j<7&&g[j].c!=p)j++;if(j==7)break;idx.push_back(j);
   }
   if(idx.size()!=r)continue;
   std::array<U,7>B;for(unsigned j=0;j<7;j++)B[j]=dy(g[j].a,g[j].b);
   std::array<U,128> R{};
   for(unsigned u=1;u<128;u++)R[u]=R[u&(u-1)]^B[__builtin_ctz(u)];
   for(unsigned u=0;u<128;u++){
    unsigned p=0;for(unsigned j=0;j<r;j++)p|=(u>>idx[j]&1)<<j;
    S[p].push_back(R[u]);
   }
  }
  for(auto &A:S){std::sort(A.begin(),A.end());A.erase(std::unique(A.begin(),A.end()),A.end());}
  return Cache.emplace(mask,std::move(S)).first->second;
 };
 std::array<uint8_t,65536> rank{},dim{};
 std::array<U,65536> row{},col{};
 for(unsigned v=0;v<65536;v++){
  Lin L;
  for(unsigned j=0;j<4;j++){
   unsigned w=v>>(4*j)&15;L.add(w);row[v]|=1<<w;
   unsigned x=0;for(unsigned i=0;i<4;i++)x|=((v>>(4*i+j))&1)<<i;
   col[v]|=1<<x;
  }
  rank[v]=L.r;
  Lin M;for(unsigned u=v;u;u&=u-1)M.add(__builtin_ctz(u));dim[v]=M.r;
 }
 using Key=std::array<unsigned,7>;
 std::map<Key,unsigned> exists;
 W attempts=0,raw=0;unsigned g,w;
 std::array<unsigned,7> foot;
 while(in>>g>>w){
  for(unsigned &u:foot)in>>u;
  Lin H;
  auto embed=[&](unsigned e,unsigned p){return dy(O[e].c,p);};
  for(unsigned e=0;e<7;e++)for(unsigned u=foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  assert(H.r==5||H.r==6);
  std::array<std::array<unsigned,64>,7> req{};
  for(unsigned e=0;e<7;e++)for(unsigned v=1;v<(1u<<H.r);v++){
   unsigned k=0;
   for(unsigned u=foot[e];u;u&=u-1)req[e][v]|=(__builtin_popcount(v&H.get(embed(e,__builtin_ctz(u))).second)&1)<<k++;
  }
  W R3=0,R4=0;
  for(unsigned v=1;v<(1u<<H.r);v++){
   unsigned m=3;
   for(unsigned k=0;k<T3.size();k++){
    const auto &T=T3[k];
    const auto [a,b,c]=T.xyz;
    if(!foot[a]||!foot[b]||!foot[c])continue;
    Key key{k,foot[a],req[a][v],foot[b],req[b][v],foot[c],req[c][v]};
    if(auto p=exists.find(key);p!=exists.end())m&=p->second;
    else{
     const auto &X=get(key[1])[key[2]],&Y=get(key[3])[key[4]],&Z=get(key[5])[key[6]];
     unsigned q=0;
     for(U x:X){if(q==3)break;for(U y:Y){if(q==3)break;
      unsigned u=rank[x]+5u*rank[y]+25u*rank[x^y];
      for(U z:Z){
       ++attempts;
       const auto i=u+125u*rank[z]+625u*rank[x^z]+3125u*rank[y^z]+15625u*rank[x^y^z];
       W F=T.P7[0][i],G=T.P7[1][i];
       if((!F||(q&1))&&(!G||(q&2)))continue;
       unsigned D[8]={
        dim[row[x]|row[y]],dim[row[x]|row[z]],dim[row[y]|row[z]],dim[row[x]|row[y]|row[z]],
        dim[col[x]|col[y]],dim[col[x]|col[z]],dim[col[y]|col[z]],dim[col[x]|col[y]|col[z]]};
       for(unsigned k=0;k<2;k++)if(!(q>>k&1))
        for(W s=k?G:F;s;s&=s-1){
         const auto &p=T.P[k][__builtin_ctzll(s)];
         bool yes=true;for(unsigned l=0;l<8;l++)yes&=D[l]<=p[7+l];
         if(yes){q|=1u<<k;break;}
        }
       if(q==3)break;
      }
     }}
     exists.emplace(key,q);m&=q;
    }
    if(!m)break;
   }
   if(m&1)R3|=W(1)<<v;if(m&2)R4|=W(1)<<v;
  }
  std::cout<<g<<' '<<w<<' '<<R3<<' '<<R4<<'\n'<<std::flush;raw+=w;
 }
 std::cerr<<"native geometry "<<raw<<" exact tested pool signatures "<<exists.size()<<" block triples "<<attempts<<'\n';
}
