// Exact relaxed-gauge rank-two correction incidence atlas for dimension-six ten-slot footprints.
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
using Leaf=std::array<U,7>;
struct Pt{unsigned a,b,c;};
std::array<std::array<unsigned,16>,16>D;
std::array<std::array<Pt,7>,36> G;
std::array<unsigned,7>C;
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> coords{};
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
Leaf block(unsigned a,unsigned b){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(a>>(4*i))&15][(b>>(4*j))&15];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
struct Lin{
 std::array<unsigned,16>P{},coord{};
 unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;coord[t]=y;++r;return true;}x^=P[t];y^=coord[t];}return false;}
 unsigned encode(unsigned x) const{unsigned y=0;while(x){const unsigned t=31-__builtin_clz(x);if(!P[t])std::abort();x^=P[t];y^=coord[t];}return y;}
};
struct Loc{
 unsigned Pattern=0;
 std::vector<unsigned> sels;
 std::array<unsigned char,36> remap{};
 std::vector<std::vector<unsigned>> choices; // distinct target patterns, indexed by blocks later
};
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3)return 1;
 Lin Out;
 for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;C[i]=c;if(!Out.add(mat(a,b),1<<i))return 2;}
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  unsigned y=0,x=mat(a,b);for(int j=15;j>=0;j--)if((x>>j&1)&&Out.P[j]){x^=Out.P[j];y^=Out.coord[j];}D[a][b]=y;
 }
 unsigned n;std::cin>>n;if(n!=36)return 3;
 for(unsigned i=0;i<n;i++){
  std::array<U,7>B;for(unsigned j=0;j<7;j++){auto&t=G[i][j];std::cin>>t.a>>t.b>>t.c;B[j]=mat(t.a,t.b);}
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=B[j];if(members[x]>>i&1)return 4;members[x]|=W(1)<<i;coords[i][x]=q;}
 }
 std::ifstream I(argv[1]);unsigned a,b,c,d;std::array<W,3>q;std::set<Leaf>S;
 while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){auto X=block(a,b),Y=block(c,d);for(unsigned i=0;i<7;i++)X[i]^=Y[i];S.insert(X);}
 std::set<U>Xs;for(auto u:S)for(U x:u)Xs.insert(x);std::array<U,65536>Id{};
 std::vector<U> Blocks(Xs.begin(),Xs.end());
 for(unsigned t=0;t<Blocks.size();t++)Id[Blocks[t]]=t;
 std::vector<Leaf> atlas;atlas.reserve(S.size());
 for(auto x:S){for(U &y:x)y=Id[y];atlas.push_back(x);}
 
 using Pattern=std::array<uint64_t,2>;
 std::map<unsigned,std::vector<Pattern>> incidence;
 std::array<std::vector<std::vector<unsigned>>,7> bucket;
 for(auto &b:bucket)b.resize(Blocks.size());
 for(unsigned i=0;i<atlas.size();i++)for(unsigned j=0;j<7;j++)bucket[j][atlas[i][j]].push_back(i);

 const size_t M=Blocks.size();
 auto Local=[&](unsigned mask)->const std::vector<Pattern>&{
  if(auto p=incidence.find(mask);p!=incidence.end())return p->second;
  std::vector<Pattern> data(M);
  std::array<std::array<unsigned char,128>,36>compress;
  for(unsigned g=0;g<36;g++){
   std::vector<unsigned> l;
   for(unsigned u=mask;u;u&=u-1){const auto t=__builtin_ctz(u);unsigned j=0;while(j<7&&G[g][j].c!=t)++j;l.push_back(j);}
   if(std::find(l.begin(),l.end(),7)!=l.end())continue;
   for(unsigned q=0;q<128;q++){
    unsigned p=0;for(unsigned k=0;k<l.size();k++)p|=((q>>l[k])&1)<<k;
    compress[g][q]=p;
   }
   for(unsigned j=0;j<M;j++)if(members[Blocks[j]]>>g&1){
     auto p=compress[g][coords[g][Blocks[j]]];data[j][p>>6]|=uint64_t(1)<<(p&63);
   }
  }
  return incidence.emplace(mask,std::move(data)).first->second;
 };
 std::ifstream O(argv[2]);std::array<unsigned,7> foot;
 unsigned orbit;W total=0;std::array<W,7>hist{};W stats[7][8]{};
 while(O>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>orbit){
  Lin H;
  auto embed=[&](unsigned e,unsigned v){unsigned z=0;for(unsigned j=0;j<4;j++)if(C[e]>>j&1)z|=v<<(4*j);return z;};
  for(unsigned e=0;e<7;e++)for(unsigned u=foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  if(H.r!=6)return 5;
  std::array<std::vector<W>,7> cache;
  for(unsigned e=0;e<7;e++){
   std::vector<unsigned> pos;
   for(unsigned u=foot[e];u;u&=u-1)pos.push_back(H.encode(embed(e,__builtin_ctz(u))));
   std::array<W,128>B{};
   for(unsigned l=1;l<64;l++){unsigned p=0;for(unsigned j=0;j<pos.size();j++)p|=(__builtin_popcount(pos[j]&l)&1)<<j;B[p]|=W(1)<<l;}
   const auto& R=Local(foot[e]);
   cache[e].resize(M);
   for(unsigned j=0;j<M;j++)for(unsigned h=0;h<2;h++)for(W p=R[j][h];p;p&=p-1)
     cache[e][j]|=B[64*h+__builtin_ctzll(p)];

  }
  W mask=0;W admitted=0;
  std::array<unsigned,7> order{0,1,2,3,4,5,6};
  std::array<size_t,7> load{};
  for(unsigned e=0;e<7;e++)for(unsigned b=0;b<M;b++)if(cache[e][b])load[e]+=bucket[e][b].size();
  std::sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return load[a]<load[b];});
  const auto e0=order[0];
  for(unsigned b=0;b<M && mask!=~W(1);b++)if(cache[e0][b]&~mask){
   for(unsigned row:bucket[e0][b]){
    const auto &A=atlas[row];
    W y=~mask&cache[e0][b];
    if(!y)break;
    for(unsigned j=1;j<7&&y;j++){const auto i=order[j];y&=cache[i][A[i]];}
    if(y){mask|=y;++admitted;}
   }
  }
  Lin P;
  unsigned lines=0,pairs=0,two_lines=0;
  std::vector<std::array<unsigned,3>> lns;
  for(unsigned v=1;v<64;v++)if(mask>>v&1){
   P.add(v);
   for(unsigned w=v+1;w<64;w++)if((v^w)>w&&(mask>>w&1)&&(mask>>(v^w)&1)){++lines;lns.push_back({v,w,v^w});}
  }
  for(unsigned j=0;j<lns.size();j++)for(unsigned k=0;k<j;k++){
   Lin Z;for(unsigned z:lns[j])Z.add(z);for(unsigned z:lns[k])Z.add(z);
   two_lines+=Z.r==4;
  }
  for(unsigned k=1;k<64;k++)if(mask>>k&1)++pairs;
  hist[P.r]+=orbit;total+=orbit;
  stats[P.r][0]+=orbit*(lines!=0);stats[P.r][1]+=orbit*(two_lines!=0);
  for(unsigned u:foot)std::cout<<u<<' ';
  std::cout<<orbit<<' '<<P.r<<' '<<pairs<<' '<<lines<<' '<<two_lines<<' '<<mask<<' '<<admitted<<'\n';
 }
 std::cerr<<"rank2 candidates "<<atlas.size()<<" block masks "<<M<<" output selections "<<total<<" ranks";
 for(unsigned i=0;i<7;i++)std::cerr<<' '<<i<<':'<<hist[i]<<"["<<stats[i][0]<<','<<stats[i][1]<<"]";std::cerr<<'\n';
}
