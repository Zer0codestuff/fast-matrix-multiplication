// Exact relaxed-gauge rank-two correction incidence atlas for dimension-five nine-slot footprints.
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
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=4)return 1;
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



 std::ifstream O(argv[2]);std::string line,tag;
 std::ofstream ledger(argv[3]);W feasible=0,all=0,qzero=0,joint=0,code=0,hard=0;
 while(std::getline(O,line)){
  std::istringstream V(line);V>>tag;if(tag!="hard")continue;
  unsigned i,j,k,f,g,l,p,r;V>>i>>j>>k>>a>>b>>c>>f>>g>>l>>p>>r;
  ++hard;
  std::array<unsigned,3> I{i,j,k},G{f,g,l};std::array<int,7> fixed;fixed.fill(-1);
  for(unsigned j=0;j<3;j++)fixed[I[j]]=G[j];
  const unsigned select=(1<<a)|(1<<b)|(1<<c);
  const auto&R=Local(select);
  Lin Code;
  for(unsigned j=0;j<4;j++){
   unsigned w=0;
   for(unsigned u=0;u<3;u++)for(unsigned v=0;v<3;v++)if(((u+1)>>(j/2)&1)&&((v+1)>>(j%2)&1))w|=1<<(3*u+v);
   if(!Code.add(w))return 9;
  }
  auto reduced=[](const Lin &S,unsigned x){for(int j=8;j>=0;j--)if(x>>j&1)x^=S.P[j];return x;};
  std::vector<unsigned> N;for(unsigned x;V>>x;)N.push_back(x);
  std::map<unsigned,std::vector<const Pair*>> bucket;
  for(const auto&A:Pairs){
   unsigned x=0;bool ok=true;
   for(unsigned j=0;j<3;j++){unsigned p=R[Id[A.Y[I[j]]]][G[j]];if(p==255){ok=false;break;}x|=p<<(3*j);}
   if(ok&&std::find(N.begin(),N.end(),x)!=N.end())bucket[x].push_back(&A);
  }
  for(auto &[u,V]:bucket)for(auto *A:V){ledger<<hard<<' '<<u;for(auto u:A->F)ledger<<' '<<u;ledger<<'\n';}
  W local[5]{};
  for(unsigned o=0;o<N.size();o++)for(unsigned u=o+1;u<N.size();u++)for(unsigned v=u+1;v<N.size();v++)for(unsigned w=v+1;w<N.size();w++){
   Lin Sub;
   for(unsigned c:{u,v,w})Sub.add(N[o]^N[c]);
   if(Sub.r!=3)continue;
   for(auto *A:bucket[N[o]])for(auto *B:bucket[N[u]])for(auto *C:bucket[N[v]])for(auto *D:bucket[N[w]]){
    ++all;++local[0];std::array<const Pair*,4> F{A,B,C,D};
    std::array<W,3> S{};
    for(auto X:F)for(unsigned j=0;j<3;j++)S[j]^=X->q[j];
    if(S!=std::array<W,3>{})continue;
    ++qzero;++local[1];
    bool good=true;Leaf X{};
    for(unsigned e=0;e<7;e++){
     W h=~W(0);
     for(auto J:F){X[e]^=J->X[e];h&=members[J->Y[e]];}
     if(fixed[e]>=0)h&=W(1)<<fixed[e];
     if(!(h&members[X[e]])){good=false;break;}
    }
    if(!good)continue;
    ++joint;++local[2];
    unsigned a=0;
    for(unsigned j=0;j<3;j++){
     auto it=Xs.find(X[I[j]]);
     unsigned s=0;
     if(it!=Xs.end())s=R[Id[X[I[j]]]][G[j]];
     else{
      unsigned ix=0;unsigned m=coords[G[j]][X[I[j]]]; 
      for(unsigned d=select;d;d&=d-1){const auto b=__builtin_ctz(d);unsigned t=0;while(t<7&&::G[G[j]][t].c!=b)++t;if(t==7)return 10;
       s|=((m>>t)&1)<<ix++;
      }
     }
     if(s==255)return 11;a|=s<<(3*j);
    }
    if(reduced(Code,a)==p)a^=N[o];
    if(reduced(Code,a))continue;
    ++code;++local[3];
    if(!reduced(Sub,a))continue;
    ++feasible;++local[4];
   }
  }
  std::cout<<i<<' '<<j<<' '<<k<<' '<<f<<' '<<g<<' '<<l<<' '<<p;
  for(auto a:local)std::cout<<' '<<a;
  std::cout<<'\n';
 }
 std::cerr<<"hard "<<hard<<" pair quadruples "<<all<<" relaxed sum-zero "<<qzero<<" true joint memberships "<<joint<<" code incidence "<<code<<" independent "<<feasible<<'\n';
}
