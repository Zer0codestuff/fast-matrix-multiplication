#include <cassert>

// q3,k7: exact rank-two corrective incidence completion on an eight-slot output rectangle.
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using U=uint16_t;using W=uint64_t;using Leaf=std::array<U,7>;
struct Pt{unsigned a,b,c;};
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> word{};
std::array<std::array<unsigned char,16>,16>D{};
Leaf block(unsigned a,unsigned b){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(a>>(4*i))&15][(b>>(4*j))&15];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
struct Rect{std::array<unsigned,3>I;unsigned E,hole;std::array<W,3> avail;std::vector<U> outcomes;};
using Masks=std::array<W,4>;
struct Slots{std::array<std::array<unsigned char,128>,36> choice;W avail;};
unsigned rank4(unsigned mask){unsigned p[4]={},n=0;while(mask){unsigned x=__builtin_ctz(mask);mask&=mask-1;while(x){unsigned i=31-__builtin_clz(x);if(!p[i]){p[i]=x;++n;break;}x^=p[i];}}return n;}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=2)return 1;
 std::array<U,16>P{};std::array<unsigned,16>idx{};std::array<Pt,7>F;
 for(unsigned i=0;i<7;i++){
   unsigned a,b,c;if(!(std::cin>>a>>b>>c))return 2;F[i]={a,b,c};U x=mat(a,b);unsigned y=1<<i;
   while(x){unsigned h=31-__builtin_clz(x);if(!P[h]){P[h]=x;idx[h]=y;break;}x^=P[h];y^=idx[h];}
   if(!x)return 3;
 }
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  U x=mat(a,b);unsigned y=0;
  for(int j=15;j>=0;j--)if((x>>j&1)&&P[j]){x^=P[j];y^=idx[j];}D[a][b]=y;
 }
 unsigned n;std::cin>>n;if(n!=36)return 4;
 std::array<std::array<Pt,7>,36> Gauges;
 for(unsigned u=0;u<n;u++){
  std::array<U,7>X;for(unsigned j=0;j<7;j++){auto&t=Gauges[u][j];std::cin>>t.a>>t.b>>t.c;X[j]=mat(t.a,t.b);}
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=X[j];if(members[x]>>u&1)return 5;members[x]|=W(1)<<u;word[u][x]=q;}
 }
 std::vector<std::array<unsigned,3>> Lines,E;
 for(unsigned i=0;i<7;i++)for(unsigned j=i+1;j<7;j++)for(unsigned k=j+1;k<7;k++)if(!(F[i].c^F[j].c^F[k].c))Lines.push_back({i,j,k});
 for(unsigned x=1;x<16;x++)for(unsigned y=x+1;y<16;y++)if((x^y)>y)E.push_back({x,y,x^y});
 if(Lines.size()!=3||E.size()!=35)return 6;
 std::vector<Slots>data(4*E.size());std::vector<Rect>R;
 for(unsigned e=0;e<E.size();e++)for(unsigned h=0;h<4;h++){
  auto&S=data[4*e+h];S.avail=0;
  for(unsigned g=0;g<36;g++){
    std::array<int,3>J{-1,-1,-1};bool ok=true;
    for(unsigned j=0;j<3;j++)if(j!=h){for(unsigned k=0;k<7;k++)if(Gauges[g][k].c==E[e][j])J[j]=k;if(J[j]<0)ok=false;}
    auto&W0=S.choice[g];W0.fill(255);if(!ok)continue;S.avail|=W(1)<<g;
    for(unsigned x=0;x<128;x++)for(unsigned l=0;l<4;l++){
      bool yes=true;for(unsigned j=0;j<3;j++)if(j!=h)if(((x>>J[j])&1)!=(__builtin_popcount(l&(j+1))&1)){yes=false;break;}
      if(yes){if(W0[x]!=255)return 7;W0[x]=l;}
    }
  }
 }
 for(auto L:Lines)for(unsigned e=0;e<E.size();e++)for(unsigned h=0;h<9;h++){
  std::array<W,3>A;bool ok=true;for(unsigned j=0;j<3;j++){A[j]=data[4*e+(h/3==j?h%3:3)].avail;if(!A[j])ok=false;}
  if(ok)R.push_back({L,e,h,A,std::vector<U>(36*36*36)});
 }
 std::ifstream I(argv[1]);unsigned a,b,c,d;std::array<W,3>q;std::set<Leaf>S;

 std::string line, tag;
 W proposals=0, passing=0, profiles=0;
 while(std::getline(I,line)){
  std::istringstream V(line);V>>tag;if(tag!="tensor")continue;
  unsigned s,t;V>>s>>t;if(s<2||s>3||t!=3)return 8;
  std::array<unsigned,7>M;for(auto&m:M)V>>m;
  std::array<std::array<unsigned,8>,7>Ltab{};
  std::array<unsigned,7>order;for(unsigned i=0;i<7;i++)order[i]=i;
  std::array<unsigned,7>ranks{};
  for(unsigned e=0;e<7;e++){
   std::array<unsigned,3> rows{};unsigned seen=0;
   for(unsigned v=0;v<(1u<<s);v++){
    unsigned p=0;for(unsigned i=0;i<s;i++)if(v>>i&1)p^=(M[e]>>(i*t))&7;Ltab[e][v]=p;seen|=1<<p;
   }
   ranks[e]=__builtin_ctz(__builtin_popcount(seen));
  }
  std::sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return ranks[a]>ranks[b];});
  std::set<std::array<unsigned,7>> rectangles;
  for(auto K:Lines){auto J=K;std::sort(J.begin(),J.end(),[&](unsigned a,unsigned b){return ranks[a]>ranks[b];});if(ranks[J[0]]>=2&&ranks[J[1]]>=2&&ranks[J[2]]>=1){std::vector<unsigned> T{J[0],J[1],J[2]};for(unsigned v:order)if(std::find(J.begin(),J.end(),v)==J.end())T.push_back(v);std::array<unsigned,7>P;std::copy(T.begin(),T.end(),P.begin());rectangles.insert(P);}}
  ++profiles;
  std::vector<std::array<unsigned,4>> As;
  for(unsigned l=0;l<(1u<<(4*s));l++){
   std::array<unsigned,4> v;unsigned z=l;for(auto &u:v){u=z&((1<<s)-1);z>>=s;}
   unsigned W=1;for(auto u:v){unsigned U=W;for(;U;U&=U-1)W|=1<<(__builtin_ctz(U)^u);}if(__builtin_popcount(W)==(1<<s))As.push_back(v);
  }
  std::array<std::array<U,8>,4096> Btab{};
  for(unsigned b=0;b<4096;b++)for(unsigned v=0;v<8;v++)for(unsigned j=0;j<4;j++)Btab[b][v]|=(__builtin_popcount(v&((b>>(3*j))&7))&1)<<j;
  for(auto O:rectangles)for(auto A:As){
   std::array<std::array<unsigned,4>,7> Q;
   for(unsigned i=0;i<7;i++)for(unsigned j=0;j<4;j++)Q[i][j]=Ltab[i][A[j]];
   for(const auto& B:Btab){
    ++proposals;Leaf X;bool ok=true;
    for(unsigned i:O){
      U z=0;for(unsigned j=0;j<4;j++)z|=B[Q[i][j]]<<(4*j);
      if(!members[z]){ok=false;break;}X[i]=z;
    }
    if(ok){S.insert(X);++passing;}
   }
  }
 }
 std::cerr<<"rank3 expansion profiles "<<profiles<<" choices "<<proposals<<" memberships "<<passing<<" matrices "<<S.size()<<'\n';

 assert(S.size()==209197);
 for(auto &X:S){for(unsigned e=0;e<7;e++){if(e)std::cout<<' ';std::cout<<X[e];}std::cout<<'\n';}
}
