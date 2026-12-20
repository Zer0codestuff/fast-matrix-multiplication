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
 std::ifstream I(argv[1]);unsigned a,b,c,d;std::array<W,3>q;std::set<Leaf>S;
 while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){auto X=block(a,b),Y=block(c,d);for(unsigned i=0;i<7;i++)X[i]^=Y[i];S.insert(X);}
 std::set<U>Xs;for(auto u:S)for(U x:u)Xs.insert(x);std::array<U,65536>Id{};
 std::vector<U> Blocks(Xs.begin(),Xs.end());
 for(unsigned t=0;t<Blocks.size();t++)Id[Blocks[t]]=t;
 std::vector<Leaf> atlas;atlas.reserve(S.size());
 for(auto x:S){for(U &y:x)y=Id[y];atlas.push_back(x);}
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
  const auto&R=Local(select);
  Lin V;
  for(unsigned j=0;j<4;j++){
   unsigned w=0;
   for(unsigned u=0;u<3;u++)for(unsigned v=0;v<3;v++)if(((u+1)>>(j/2)&1)&&((v+1)>>(j%2)&1))w|=1<<(3*u+v);
   if(!V.add(w))return 9;
  }
  std::array<std::set<unsigned>,512> pool;
  std::vector<std::array<unsigned,3>> witness(512);
  for(unsigned s=0;s<atlas.size();s++){
   const auto&A=atlas[s];unsigned x=0;bool ok=true;
   for(unsigned j=0;j<3;j++){unsigned p=R[A[I[j]]][G[j]];if(p==255){ok=false;break;}x|=p<<(3*j);}
   if(!ok)continue;
   unsigned y=x;for(int j=8;j>=0;j--)if(y>>j&1)y^=V.P[j];
   pool[y].insert(x);
  }
  unsigned mx=0,rt=0,orbs=0;
  for(unsigned p=0;p<512;p++)if(!pool[p].empty()){
   ++orbs;auto &U=pool[p];Lin Z;const unsigned x=*U.begin();
   for(unsigned y:U)Z.add(x^y);
   if(p==0&&Z.r)return 10;
   if(Z.r>rt)rt=Z.r;
   mx=std::max(mx,unsigned(U.size()));
   if(Z.r>=3){std::cout<<"hard "<<i<<' '<<j<<' '<<k<<' '<<a<<' '<<b<<' '<<c<<' '<<f<<' '<<g<<' '<<l<<' '<<p<<' '<<Z.r;for(auto u:U)std::cout<<' '<<u;std::cout<<'\n';}
  }
  hist[rt]+=orb;all+=orb;
  std::cout<<"orbit "<<i<<' '<<j<<' '<<k<<' '<<a<<' '<<b<<' '<<c<<' '<<f<<' '<<g<<' '<<l<<' '<<orb<<' '<<mx<<' '<<rt<<' '<<orbs<<'\n';
 }
 std::cerr<<"full rectangles "<<all<<" largest affine ranks";for(unsigned i=0;i<5;i++)std::cerr<<' '<<i<<':'<<hist[i];std::cerr<<'\n';
}
