#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Span{std::array<unsigned,12>P{};unsigned r=0;bool add(unsigned x){while(x){unsigned i=31-__builtin_clz(x);if(!P[i]){P[i]=x;++r;return true;}x^=P[i];}return false;}};
const std::array<std::array<unsigned,3>,3>Lines={std::array<unsigned,3>{0,1,5},std::array<unsigned,3>{0,2,3},std::array<unsigned,3>{0,4,6}};
std::array<std::vector<std::vector<unsigned>>,5> spaces, GL;
std::array<std::unordered_set<W>,3> projected;
std::unordered_map<W,W> memo;
using Triple=std::array<U,3>;
struct Lin{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 unsigned get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){assert(A[z]);x^=A[z];y^=T[z];}return y;}
};
unsigned linear(const std::vector<unsigned>&M,unsigned x){unsigned y=0;for(unsigned i=0;i<M.size();i++)if(x>>i&1)y^=M[i];return y;}
unsigned parity(unsigned x){return __builtin_popcount(x)&1;}
U mat(unsigned a,unsigned b){U X=0;for(unsigned i=0;i<4;i++)if(a>>i&1)X|=b<<(4*i);return X;}
void makeSpaces(unsigned n){
 for(unsigned s=1;s<(1u<<n);s++){/* dimensions via RREF below */}
 std::vector<unsigned> pivots;
 auto generate=[&](auto &self,unsigned d,unsigned next)->void{
  if(d==0){
   std::vector<unsigned>B;
   auto f=[&](auto &add,unsigned i)->void{
    if(i==pivots.size()){spaces[n].push_back(B);return;}
    unsigned b=(1<<pivots[i])-1;for(auto u:pivots)b&=~(1<<u);
    for(unsigned a=b;;a=(a-1)&b){B.push_back(a|(1<<pivots[i]));add(add,i+1);B.pop_back();if(!a)break;}
   };f(f,0);return;
  }
  for(unsigned i=next;i+d<=n;i++){pivots.push_back(i);self(self,d-1,i+1);pivots.pop_back();}
 };
 for(unsigned d=1;d<=n;d++)generate(generate,d,0);
 std::vector<unsigned> A;
 auto invert=[&](auto&self,Span P)->void{
  if(A.size()==n){GL[n].push_back(A);return;}
  for(unsigned l=1;l<(1u<<n);l++){Span Q=P;if(!Q.add(l))continue;A.push_back(l);self(self,Q);A.pop_back();}
 };if(n<=3)invert(invert,Span{});
}
W key(const Triple& X){return W(X[0])|(W(X[1])<<16)|(W(X[2])<<32);}
W canon(Triple X){
 const W z=key(X);if(auto p=memo.find(z);p!=memo.end())return p->second;
 std::vector<unsigned> R,C;Span L,P;
 for(unsigned i=0;i<4;i++){unsigned x=0;for(unsigned j=0;j<3;j++)x|=((X[j]>>(4*i))&15)<<(4*j);if(L.add(x))R.push_back(i);}
 for(unsigned c=0;c<4;c++){unsigned x=0;for(unsigned i=0;i<R.size();i++)for(unsigned j=0;j<3;j++)if(X[j]>>(4*R[i]+c)&1)x|=1<<(4*j+i);if(P.add(x))C.push_back(c);}
 bool transp=R.size()>C.size();if(transp)std::swap(R,C);
 unsigned r=R.size(), t=C.size();
 if(!r)return 0;
 if(r>3)return ~W(0);
 std::vector<std::array<unsigned,3>> v;
 for(unsigned j=0;j<t;j++){
  std::array<unsigned,3>a{};for(unsigned i=0;i<r;i++)for(unsigned e=0;e<3;e++){const unsigned k=transp?4*C[j]+R[i]:4*R[i]+C[j];if(X[e]>>k&1)a[e]|=1<<i;}
  v.push_back(a);
 }
 W best=~W(0);
 for(const auto&A:GL[r]){
  Span Q;
  for(auto a:v){unsigned x=0;for(unsigned j=0;j<3;j++)x|=linear(A,a[j])<<(r*j);Q.add(x);}
  assert(Q.r==t);
  W e=(transp?1:0)|(r<<1)|(t<<4);unsigned out=7;
  for(unsigned i=0;i<3*r;i++)if(Q.P[i]){for(unsigned j=i+1;j<3*r;j++)if(Q.P[j]>>i&1)Q.P[j]^=Q.P[i];}
  for(unsigned i=0;i<3*r;i++)if(Q.P[i]){e|=W(Q.P[i])<<out;out+=3*r;}
  best=std::min(best,e);
 }
 memo[z]=best;return best;
}
unsigned rank(U x){Span S;for(unsigned r=0;r<4;r++)S.add((x>>(4*r))&15);return S.r;}
int main(int argc,char**argv){
 if(argc!=5)return 1;
 for(unsigned i=1;i<=4;i++)makeSpaces(i);
 std::unordered_set<W> all[3];unsigned total_profile=0;
 for(unsigned m=1;m<=3;m++){
  std::ifstream I(argv[m]);std::string line,tag;
  while(std::getline(I,line)){
   std::istringstream V(line);V>>tag;if(tag!="tensor")continue;
   unsigned s,t;V>>s>>t;std::array<unsigned,7>M;for(auto& u:M)V>>u;++total_profile;
   for(unsigned q=0;q<3;q++)for(auto& J:spaces[t]){
    Triple X;
    for(unsigned e=0;e<3;e++){U z=0;for(unsigned i=0;i<s;i++)for(unsigned j=0;j<J.size();j++)z|=parity(((M[Lines[q][e]]>>(i*t))&((1u<<t)-1))&J[j])<<(4*i+j);X[e]=z;}
    std::array<unsigned,3>R={rank(X[0]),rank(X[1]),rank(X[2])};std::sort(R.begin(),R.end());if(R[1]<1||R[2]<2)continue;
    projected[q].insert(canon(X));
   }
  }
 }
 std::cerr<<"projected profiles "<<total_profile<<" canonical";for(auto&S:projected)std::cerr<<' '<<S.size();std::cerr<<'\n';
 unsigned n;std::array<unsigned,7> outer;
 for(auto &c:outer){unsigned a,b;std::cin>>a>>b>>c;}std::cin>>n;assert(n==36);
 std::array<std::array<unsigned,7>,36>C;
 std::array<std::array<U,128>,36>M;
 for(unsigned g=0;g<n;g++){
  std::array<U,7>B;for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;B[i]=mat(a,b);C[g][i]=c;}
  for(unsigned x=0;x<128;x++){U z=0;for(unsigned i=0;i<7;i++)if(x>>i&1)z^=B[i];M[g][x]=z;}
 }
 std::vector<std::array<unsigned,3>> plane;
 for(unsigned x=1;x<16;x++)for(unsigned y=x+1;y<16;y++)if((x^y)>y)plane.push_back({x,y,x^y});assert(plane.size()==35);
 std::set<std::array<unsigned,8>> hard;std::ifstream R(argv[4]);
 for(std::array<unsigned,8> v;R>>v[0]>>v[1]>>v[2]>>v[3]>>v[4]>>v[5]>>v[6]>>v[7];)hard.insert(v);
 assert(hard.size()==3888);
 std::map<unsigned,std::vector<unsigned>> codes;unsigned nc;std::cin>>nc;assert(nc==5);for(unsigned j=0;j<nc;j++){unsigned c,nc;std::cin>>c>>nc;auto &T=codes[c];for(unsigned v=0;v<nc;v++){unsigned u;std::cin>>u;assert(__builtin_popcount(u)==3);T.push_back(u);}}
 unsigned i;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,b0=0,b1=0,b2=0,no=0,yes=0;
 while(std::cin>>i>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  W cand,r4;unsigned ns;std::cin>>cand>>r4>>ns;assert(cand&&ns);
  std::vector<std::pair<unsigned,std::vector<W>>> charts;W union0=0;
  for(unsigned j=0;j<ns;j++){
   unsigned c,n;std::cin>>c>>n;std::vector<W> U(n);
   for(W &u:U){std::cin>>u;for(unsigned j=0;j<codes.at(c).size();j++)union0|=W(1)<<(u>>(5*j)&31);}
   charts.emplace_back(c,std::move(U));
  }
  assert(!(union0&~cand) && !(union0&1));cand=union0;
  unsigned q=0;while(q<3&&Lines[q]!=E)++q;assert(q<3);
  unsigned fm=foot[E[0]]|foot[E[1]]|foot[E[2]];assert(__builtin_popcount(fm)==3);
  std::array<unsigned,3> S;for(unsigned j=0;j<3;j++){S[j]=__builtin_ctz(fm);fm&=fm-1;}
  auto it=std::find(plane.begin(),plane.end(),S);assert(it!=plane.end());const unsigned k=it-plane.begin();
  unsigned idx=9;for(unsigned j=0;j<3;j++)for(unsigned t=0;t<3;t++)if(!(foot[E[j]]>>S[t]&1)){assert(idx==9);idx=3*j+t;}assert(idx<9);
  bool can_two=hard.count({E[0],E[1],E[2],k,idx,g[0],g[1],g[2]});
  std::array<std::array<std::vector<U>,4>,3> F;
  for(unsigned i=0;i<3;i++){
   unsigned h=g[i];std::array<int,3>J{-1,-1,-1};
   for(unsigned j=0;j<3;j++)if(idx!=3*i+j){for(unsigned z=0;z<7;z++)if(C[h][z]==S[j])J[j]=z;assert(J[j]>=0);}
   for(unsigned x=0;x<128;x++)for(unsigned l=0;l<4;l++){
    bool ok=true;for(unsigned j=0;j<3;j++)if(J[j]>=0&&((x>>J[j])&1)!=parity(l&(j+1))){ok=false;break;}if(ok)F[i][l].push_back(M[h][x]);
   }
  }
  Lin H;for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(mat(outer[e],__builtin_ctz(p)),1<<H.r);assert(H.r==5);
  std::array<std::array<unsigned,2>,2> HC;
  for(unsigned v=0;v<2;v++)for(unsigned w=0;w<2;w++)HC[v][w]=H.get(mat(outer[E[v]],S[w]));
  std::map<std::pair<unsigned,unsigned>,bool> cache;
  uint32_t allowed=0;
  for(W z=cand;z;z&=z-1){
   const unsigned p=__builtin_ctzll(z);unsigned s=0,t=0;
   for(unsigned j=0;j<2;j++){s|=parity(HC[0][j]&p)<<j;t|=parity(HC[1][j]&p)<<j;}
   if(!(s|t)){allowed|=1u<<p;continue;}
   if(s&&t&&s!=t&&!can_two){++b2;continue;}
   const auto K=std::pair{s,t};auto x=cache.find(K);bool hit=false;
   if(x!=cache.end())hit=x->second;else{
    for(U x:F[0][s]){if(hit)break;for(U y:F[1][t]){if(hit)break;for(U z:F[2][s^t]){++b0;if(projected[q].count(canon({x,y,z}))){hit=true;break;}}}}
    cache[K]=hit;++b1;
   }
   if(hit)allowed|=1u<<p;
  }
  for(auto [code,L]:charts){
   const auto &T=codes.at(code);std::cout<<i<<' '<<g[0]<<' '<<g[1]<<' '<<g[2]<<' '<<code;
   for(W enc:L){
    ++total;
    bool ok=true;for(unsigned j=0;j<T.size();j++)if(!(allowed>>(enc>>(5*j)&31)&1)){ok=false;break;}
    if(ok){std::cout<<' '<<enc;++yes;}else ++no;
   }
   std::cout<<'\n';
  }
 }
 std::cerr<<"maps "<<total<<" block scans "<<b0<<" exact covariance chart scans "<<b1<<" rank-two absent hard-gauge cuts "<<b2<<" negative "<<no<<" positive "<<yes<<'\n';
}
