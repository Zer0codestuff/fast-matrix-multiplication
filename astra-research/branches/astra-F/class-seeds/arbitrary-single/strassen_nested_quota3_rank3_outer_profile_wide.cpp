// Rank-three correction structural pilot: enumerate left contraction profiles up to GL(3) normalizing one slice.
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
using B=uint16_t;using W=uint64_t;
std::array<int,65536> native;
std::array<std::array<int8_t,4096>,4096> contraction;
std::array<unsigned,4096> kernel{}, individual{};
std::array<unsigned,7> lines{3,5,0,0,0,0,0};
std::vector<std::array<unsigned,3>> Lines;
std::array<std::array<W,5>,4> visited{}, profile{}, hard{};
unsigned ps[3][5][5][5]{};
std::set<std::vector<unsigned>> hardProfiles;
struct Span {std::array<unsigned,12>P{};unsigned r=0;
 bool add(unsigned x){while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;++r;return true;}x^=P[t];}return false;}
};
B mat(unsigned a,unsigned b){B X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
unsigned kf(unsigned u){
 std::array<unsigned,3> a={u&15,(u>>4)&15,u>>8};unsigned ret=0;
 for(unsigned b=1;b<8;b++){unsigned x=0;for(unsigned i=0;i<3;i++)if(b>>i&1)x^=a[i];if(!x)ret|=1<<b;}
 return ret;
}
bool good(const std::vector<unsigned>&L){unsigned k=254;for(unsigned x:L){k&=kernel[x];if(!k)return true;}return false;}
std::vector<unsigned> basis(const std::vector<unsigned>&L){Span P;std::vector<unsigned> B;for(unsigned x:L)if(P.add(x))B.push_back(x);return B;}
void report(unsigned r,const std::vector<unsigned>&L,const std::vector<unsigned>&Z){
 std::array<Span,7> rks;auto B=basis(Z);
 for(unsigned v:B){for(unsigned e=0;e<7;e++){unsigned col=0;for(unsigned i=0;i<L.size();i++){const int x=contraction[L[i]][v];assert(x>=0);col|=((x>>e)&1)<<i;}rks[e].add(col);}}
 bool hit=false,amb=false;
 for(unsigned i=0;i<3;i++){auto D=Lines[i];unsigned a=rks[D[0]].r,b=rks[D[1]].r,c=rks[D[2]].r;++ps[i][a][b][c];
  std::array<unsigned,3>P={a,b,c};std::sort(P.begin(),P.end());hit|=P[1]>=1&&P[2]>=2;amb|=P[1]>=2&&P[2]>=2;
 }
 ++visited[r][L.size()];profile[r][L.size()]+=hit;hard[r][L.size()]+=amb;
 if(hit){
  std::vector<unsigned> a;
  a.push_back(L.size());a.push_back(B.size());
  for(unsigned e=0;e<7;e++){unsigned block=0;for(unsigned i=0;i<L.size();i++)for(unsigned j=0;j<B.size();j++)if(contraction[L[i]][B[j]]>>e&1)block|=1<<(i*B.size()+j);a.push_back(block);}
  hardProfiles.insert(a);
 }
 if(hit&&profile[r][L.size()]<=5){
  std::cerr<<"hard "<<r<<" L";for(auto x:L)std::cerr<<' '<<x;std::cerr<<" Z";for(auto x:B)std::cerr<<' '<<x;std::cerr<<" ranks";for(auto &u:rks)std::cerr<<' '<<u.r;std::cerr<<'\n';
 }
}
void dfs(unsigned r,unsigned fix,std::vector<unsigned>&L,std::vector<unsigned>&EL,const std::vector<unsigned>&Z,int cap){
 if(good(EL))report(r,L,Z);
 if(L.size()==4)return;
 unsigned low=(1<<cap)-1;
 for(unsigned p=0;p<(unsigned)cap;p++){
  if(p==fix)continue;
  unsigned rest=(1<<p)-1;if(fix<p)rest&=~(1<<fix);
  for(unsigned q=rest;;q=(q-1)&rest){
   unsigned u=(1<<p)|q;bool ok=individual[u]<=r;
   if(ok&&r<3)for(unsigned l:EL)if(individual[l^u]>r){ok=false;break;}
   if(ok){
    std::vector<unsigned> J;
    unsigned k=254;
    for(unsigned z:Z)if(contraction[u][z]>=0){J.push_back(z);k&=kernel[z];}
    if(!k){
     L.push_back(u);unsigned old=EL.size();for(unsigned i=0;i<old;i++)EL.push_back(EL[i]^u);
     dfs(r,fix,L,EL,J,p);
     EL.resize(old);L.pop_back();
    }
   }
   if(!q)break;
  }
 }
}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 std::array<unsigned,7>A,B,C;
 for(unsigned i=0;i<7;i++)std::cin>>A[i]>>B[i]>>C[i];
 for(unsigned i=0;i<7;i++)for(unsigned j=i+1;j<7;j++)for(unsigned k=j+1;k<7;k++)if((C[i]^C[j]^C[k])==0)Lines.push_back({i,j,k});
 assert(Lines.size()==3);
 native.fill(-1);for(unsigned n=0;n<128;n++){unsigned x=0;for(unsigned i=0;i<7;i++)if(n>>i&1)x^=mat(A[i],B[i]);assert(native[x]<0);native[x]=n;}
 for(unsigned u=0;u<4096;u++){kernel[u]=kf(u);individual[u]=3-__builtin_ctz(__builtin_popcount(kernel[u])+1);
  for(unsigned v=0;v<4096;v++)contraction[u][v]=native[mat(u&15,v&15)^mat((u>>4)&15,(v>>4)&15)^mat(u>>8,v>>8)];
 }
 const unsigned requested=argc<2?3:std::stoi(argv[1]);unsigned roots=0;
 for(unsigned fix=0;fix<4096;fix++){
  if(individual[fix]!=requested)continue;
  // Canonical bases of the nonzero outer column space of fix, padded with zero columns.
  std::array<unsigned,3> a={fix&15,(fix>>4)&15,fix>>8};bool canon=true;
  for(unsigned i=0;i<3;i++){
   if(i>=requested){if(a[i])canon=false;continue;}
   if(!a[i]){canon=false;continue;}
   unsigned pi=31-__builtin_clz(a[i]);
   if(i&&a[i-1]>a[i])canon=false;
   for(unsigned j=0;j<requested;j++)if(i!=j&&(a[j]>>pi&1))canon=false;
  }
  if(!canon)continue;
  ++roots;
  std::vector<unsigned>Z;
  for(unsigned v=1;v<4096;v++)if(contraction[fix][v]>=0)Z.push_back(v);
  if(!good(Z))continue;
  std::vector<unsigned>L{fix},EL{0,fix};dfs(requested,31-__builtin_clz(fix),L,EL,Z,12);
  std::cerr<<"finished root "<<requested<<' '<<fix<<" starting right "<<Z.size()<<'\n';
 }
 for(const auto&a:hardProfiles){std::cout<<"tensor";for(auto x:a)std::cout<<' '<<x;std::cout<<'\n';}
 std::cout<<"roots "<<roots<<'\n';
 for(unsigned d=1;d<=4;d++)std::cout<<"depth "<<d<<" both-3 viable "<<visited[requested][d]<<" 1,2,2 or better "<<profile[requested][d]<<" X,2,2 or better "<<hard[requested][d]<<'\n';
 for(unsigned i=0;i<3;i++)for(unsigned a=0;a<5;a++)for(unsigned b=0;b<5;b++)for(unsigned c=0;c<5;c++)if(ps[i][a][b][c])std::cout<<i<<' '<<a<<' '<<b<<' '<<c<<' '<<ps[i][a][b][c]<<'\n';
}
