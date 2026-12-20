// Exact relaxed-gauge rank-two correction incidence atlas for dimension-five nine-slot footprints.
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
 struct Pair{std::array<W,3> q; Leaf X,Y;std::array<unsigned,4> F;};
 std::ifstream A(argv[1]);unsigned a,b,c,d;std::array<W,3>q;std::vector<Pair> Pairs;std::set<U> Xs;
 while(A>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){auto X=block(a,b),Y=block(c,d);for(unsigned i=0;i<7;i++)Y[i]^=X[i];Pairs.push_back({q,X,Y,{a,b,c,d}});for(U y:Y)Xs.insert(y);}
 std::array<U,65536>Id{};
 std::vector<U> Blocks(Xs.begin(),Xs.end());
 for(unsigned t=0;t<Blocks.size();t++)Id[Blocks[t]]=t;
 std::map<unsigned,std::vector<std::array<unsigned char,36>>> incidence;
 const size_t M=Blocks.size();
 auto Local=[&](unsigned mask)->const std::vector<std::array<unsigned char,36>>&{
  if(auto p=incidence.find(mask);p!=incidence.end())return p->second;
  std::vector<std::array<unsigned char,36>> data(M);
  for(auto &u:data)u.fill(255);
  std::array<std::array<unsigned char,128>,36>compress;
  for(unsigned g=0;g<36;g++){
   std::vector<unsigned> l;
   for(unsigned u=mask;u;u&=u-1){const auto t=__builtin_ctz(u);unsigned j=0;while(j<7&&G[g][j].c!=t)++j;l.push_back(j);}
   if(std::find(l.begin(),l.end(),7)!=l.end())continue;
   for(unsigned q=0;q<128;q++){
    unsigned p=0;for(unsigned k=0;k<l.size();k++)p|=((q>>l[k])&1)<<k;
    compress[g][q]=p;
   }
   for(unsigned j=0;j<M;j++)if(members[Blocks[j]]>>g&1)data[j][g]=compress[g][coords[g][Blocks[j]]];
  }
  return incidence.emplace(mask,std::move(data)).first->second;
 };


 std::ifstream O(argv[2]);unsigned i,j,k,h,f,g,l,orb;W all=0;std::array<W,5> hist{};
 while(O>>i>>j>>k>>a>>b>>c>>h>>f>>g>>l>>orb){
  if(h!=9)return 8;
  std::array<unsigned,3> I{i,j,k},E{a,b,c},G{f,g,l};
  const unsigned select=(1<<a)|(1<<b)|(1<<c);
  if(select!=((1<<1)|(1<<8)|(1<<9)))continue;
  const auto&R=Local(select);
  Lin V;
  for(unsigned j=0;j<4;j++){
   unsigned w=0;
   for(unsigned u=0;u<3;u++)for(unsigned v=0;v<3;v++)if(((u+1)>>(j/2)&1)&&((v+1)>>(j%2)&1))w|=1<<(3*u+v);
   if(!V.add(w))return 9;
  }
  std::array<unsigned,5>N{72,83,139,144,288};
  std::array<W,5> rec{},zero{};
  std::array<std::set<std::array<W,3>>,5> labels;
  for(const auto&A:Pairs){
   unsigned x=0;bool ok=true;
   for(unsigned j=0;j<3;j++){unsigned p=R[Id[A.Y[I[j]]]][G[j]];if(p==255){ok=false;break;}x|=p<<(3*j);}
   if(!ok)continue;
   auto f=std::find(N.begin(),N.end(),x);if(f==N.end())continue;
   unsigned s=f-N.begin();++rec[s];zero[s]+=A.q==std::array<W,3>{};labels[s].insert(A.q);
  }
  std::cout<<i<<' '<<j<<' '<<k<<' '<<a<<' '<<b<<' '<<c<<' '<<f<<' '<<g<<' '<<l<<' '<<orb;
  for(unsigned p=0;p<5;p++)std::cout<<' '<<rec[p]<<' '<<zero[p]<<' '<<labels[p].size();
  std::cout<<'\n';
 }
}
