// Full rank-three native-compatible corrections, exact physical expansion
// anchored by one rank>=2 inner block from the actual retained output slots.
#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <array>
#include <vector>
#include <map>
#include <set>
#include <unordered_set>
using U=uint16_t;using W=uint64_t;using Q7=std::array<U,7>;using A4=std::array<U,4>;
struct R{unsigned a,b,c;};std::array<R,7>F;
std::array<bool,65536> native{};
struct Lin{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 unsigned get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){assert(A[z]);x^=A[z];y^=T[z];}return y;}
};
struct Rank{std::vector<unsigned>A,B;unsigned r=0;};
Rank factor(U X){
 Rank Q;Lin L;std::array<unsigned,4>C{};
 for(unsigned j=0;j<4;j++){
  for(unsigned i=0;i<4;i++)C[j]|=((X>>(4*i+j))&1)<<i;
  if(L.add(C[j],1<<L.r))Q.A.push_back(C[j]);
 }
 Q.r=L.r;Q.B.resize(L.r);
 for(unsigned j=0;j<4;j++){unsigned w=L.get(C[j]);for(unsigned k=0;k<L.r;k++)Q.B[k]|=(w>>k&1)<<j;}
 U check=0;for(unsigned i=0;i<Q.r;i++)check^=rc3::mat(Q.A[i],Q.B[i]);assert(check==X);return Q;
}
std::array<unsigned,16> coords(std::vector<unsigned> X,unsigned d){
 Lin H;for(unsigned u:X){const unsigned w=1<<H.r;assert(H.add(u,w));}
 for(unsigned i=0;i<d;i++){const unsigned w=1<<H.r;H.add(1<<i,w);}
 assert(H.r==d);std::array<unsigned,16>B{};for(unsigned i=0;i<(1u<<d);i++)B[i]=H.get(i);return B;
}
U apply(U u,const std::array<unsigned,16>&A,const std::array<unsigned,16>&B){
 U x=0;for(unsigned w=u;w;w&=w-1){const unsigned j=__builtin_ctz(w);x^=rc3::mat(A[1<<(j/4)],B[1<<(j%4)]);}return x;
}
unsigned rank_full(const Q7&Q){
 std::array<U,16>M{};
 for(unsigned e=0;e<7;e++)for(unsigned i=0;i<4;i++)if(F[e].a>>i&1)for(unsigned j=0;j<4;j++)if(F[e].b>>j&1)for(unsigned r=0;r<4;r++)M[4*i+r]^=((Q[e]>>(4*r))&15)<<(4*j);
 Lin L;for(U u:M)L.add(u);return L.r;
}
unsigned linear(const std::vector<unsigned>&A,unsigned u){unsigned x=0;for(unsigned k=0;k<A.size();k++)if(u>>k&1)x^=A[k];return x;}
std::map<std::pair<A4,unsigned>,std::vector<std::array<U,16>>> cached;
const std::vector<std::array<U,16>>& completions(const A4 &X,unsigned r,unsigned d){
 auto key=std::pair{X,d};auto it=cached.find(key);if(it!=cached.end())return it->second;
 std::vector<std::array<U,16>> R;
 auto rec=[&](auto &self,unsigned r0,A4 T,Lin B)->void{
  if(r0==d){std::array<U,16>M{};for(unsigned u=0;u<(1u<<d);u++)for(unsigned j=0;j<d;j++)if(u>>j&1)M[u]^=T[j];R.push_back(M);return;}
  for(unsigned u=1;u<16;u++){
   auto C=B;if(!C.add(u))continue;T[r0]=u;self(self,r0+1,T,C);
  }
 };
 Lin B;for(unsigned j=0;j<r;j++)assert(B.add(X[j]));rec(rec,r,X,B);
 return cached.emplace(key,std::move(R)).first->second;
}
struct Hash{
 std::size_t operator()(const Q7&Q)const{W x=0xcbf29ce484222325ULL;for(U w:Q){x^=w;x*=0x100000001b3ULL;}return x;}
};
int main(int argc,char**argv){
 if(argc!=2)return 1;std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 unsigned n;std::cin>>n;assert(n==36);for(unsigned j=0;j<n;j++){
  std::array<U,7>A;for(auto &u:A){unsigned a,b,c;std::cin>>a>>b>>c;u=rc3::mat(a,b);}
  for(unsigned m=0;m<128;m++){U x=0;for(unsigned j=0;j<7;j++)if(m>>j&1)x^=A[j];native[x]=true;}
 }
 std::array<std::array<std::vector<std::pair<U,Rank>>,4>,7> targets;
 std::ifstream input(argv[1]);
 for(unsigned a=0;a<7;a++){
  unsigned e,k;input>>e>>k;assert(e==a);
  for(unsigned s=0;s<k;s++){unsigned m;input>>m;assert(m<65536&&native[m]);auto D=factor(m);assert(D.r==1);targets[e][D.r].emplace_back(m,std::move(D));}
 }
 std::array<std::string,3> file{"strassen_nested_quota3_rank3_outer_profile_wide_r1.txt","strassen_nested_quota3_rank3_outer_profile_wide_r2.txt","strassen_nested_quota3_rank3_outer_profile_wide_r3.txt"};
 for(unsigned j=1;j<=4;j++)rc3::makeSpaces(j);
 std::array<std::array<std::vector<unsigned>,168>,4> dual;
 for(unsigned r=1;r<=3;r++)for(unsigned i=0;i<rc3::GL[r].size();i++){
  auto A=rc3::GL[r][i];auto &B=dual[r][i];for(unsigned j=0;j<r;j++)for(unsigned u=1;u<(1u<<r);u++){
   unsigned z=0;for(unsigned k=0;k<r;k++)z|=rc3::parity(u&A[k])<<k;if(z==(1u<<j))B.push_back(u);
  }
  assert(B.size()==r);
 }
 std::set<std::array<U,9>> profiles;
 for(auto &file0:file){
  std::ifstream I(file0);std::string line,tag;
  while(std::getline(I,line)){
   std::istringstream V(line);V>>tag;if(tag!="tensor")continue;unsigned s,t;V>>s>>t;std::array<unsigned,7>M;for(auto &u:M)V>>u;
   for(auto &J:rc3::spaces[t]){
    Q7 X{};for(unsigned e=0;e<7;e++)for(unsigned i=0;i<s;i++)for(unsigned j=0;j<J.size();j++) X[e]|=rc3::parity(((M[e]>>(i*t))&((1u<<t)-1))&J[j])<<(4*i+j);
    if(rank_full(X)!=3 || std::any_of(X.begin(),X.end(),[](U x){return rc3::rank(x)>1;}))continue;
    std::array<U,9> A{U(s),U(J.size())};for(unsigned e=0;e<7;e++)A[e+2]=X[e];profiles.insert(A);
   }
  }
 }
 std::cerr<<"rank3 compact profiles "<<profiles.size()<<'\n';
 W visits=0,passed=0,pr=0;std::unordered_set<Q7,Hash> out;
 for(auto &P:profiles){
  ++pr;const unsigned s=P[0],t=P[1];Q7 M;for(unsigned e=0;e<7;e++)M[e]=P[e+2];
  std::array<unsigned,7> rk;for(unsigned e=0;e<7;e++)rk[e]=rc3::rank(M[e]);
  for(unsigned e=0;e<7;e++){
   const unsigned r=rk[e];if(r!=1||targets[e][r].empty())continue;
   const auto D=factor(M[e]);assert(D.r==r);
   const auto C=coords(D.A,s),B=coords(D.B,t);
   std::array<std::vector<std::pair<unsigned,unsigned>>,7> Z;
   for(unsigned j=0;j<7;j++)for(unsigned m=apply(M[j],C,B);m;m&=m-1){const auto z=__builtin_ctz(m);Z[j].emplace_back(z/4,z%4);}
   std::array<unsigned,6> O;for(unsigned j=0,k=0;j<7;j++)if(e!=j)O[k++]=j;
   std::sort(O.begin(),O.end(),[&](unsigned a,unsigned b){return rk[a]>rk[b];});
   for(auto &[x,Q]:targets[e][r])for(unsigned g=0;g<rc3::GL[r].size();g++){
    A4 a{},b{};for(unsigned j=0;j<r;j++){a[j]=linear(Q.A,rc3::GL[r][g][j]);b[j]=linear(Q.B,dual[r][g][j]);}
    auto &L=completions(a,r,s);auto &R=completions(b,r,t);
    for(auto &A:L)for(auto &B:R){
     ++visits;Q7 X;X[e]=x;bool ok=true;
     for(unsigned j:O){U q=0;for(auto [k,l]:Z[j])q^=rc3::mat(A[1<<k],B[1<<l]);if(!native[q]){ok=false;break;}X[j]=q;}
     if(ok){++passed;out.insert(X);}
    }
   }
  }
  if(pr%256==0)std::cerr<<"profiles "<<pr<<" expansions "<<visits<<" passed "<<passed<<" distinct "<<out.size()<<'\n';
 }
 std::vector<Q7> R(out.begin(),out.end());std::sort(R.begin(),R.end());
 for(auto &Q:R){assert(rank_full(Q)==3);for(unsigned j=0;j<7;j++){if(j)std::cout<<' ';std::cout<<Q[j];}std::cout<<'\n';}
 std::cerr<<"complete profiles "<<profiles.size()<<" expansions "<<visits<<" passed "<<passed<<" distinct "<<R.size()<<'\n';
}
