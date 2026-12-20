// Exact four-block projection atlas for rank-three W* corrections,
// keeping the same compatible gauge of each singleton across all four triangles.
#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <array>
#include <cstdint>
#include <map>
#include <set>
using U=uint16_t;using W=uint64_t;using Quad=std::array<U,4>;using Five=std::array<U,5>;using V128=unsigned __int128;
struct Lin{std::array<unsigned,20>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 unsigned get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){assert(A[z]);x^=A[z];y^=T[z];}return y;}
};
W key(const Quad&X){return W(X[0])|(W(X[1])<<16)|(W(X[2])<<32)|(W(X[3])<<48);}
std::unordered_map<W,W> memo;
W canon(const Quad&X){
 const W z=key(X);if(auto p=memo.find(z);p!=memo.end())return p->second;
 std::vector<unsigned> R,C;Lin L,P;
 for(unsigned i=0;i<4;i++){unsigned x=0;for(unsigned j=0;j<4;j++)x|=((X[j]>>(4*i))&15)<<(4*j);if(L.add(x))R.push_back(i);}
 for(unsigned c=0;c<4;c++){unsigned x=0;for(unsigned i=0;i<R.size();i++)for(unsigned j=0;j<4;j++)if(X[j]>>(4*R[i]+c)&1)x|=1<<(4*j+i);if(P.add(x))C.push_back(c);}
 bool transp=R.size()>C.size();if(transp)std::swap(R,C);
 unsigned r=R.size(), t=C.size();if(!r)return 0;if(r>3)return ~W(0);
 std::vector<std::array<unsigned,4>> v;
 for(unsigned j=0;j<t;j++){
  std::array<unsigned,4>a{};for(unsigned i=0;i<r;i++)for(unsigned e=0;e<4;e++){const unsigned k=transp?4*C[j]+R[i]:4*R[i]+C[j];if(X[e]>>k&1)a[e]|=1<<i;}
  v.push_back(a);
 }
 W best=~W(0);
 for(const auto&A:rc3::GL[r]){
  Lin Q;
  for(auto a:v){unsigned x=0;for(unsigned j=0;j<4;j++)x|=rc3::linear(A,a[j])<<(r*j);Q.add(x);}
  assert(Q.r==t);
  W e=(transp?1:0)|(r<<1)|(t<<4);unsigned out=7;
  for(unsigned i=0;i<4*r;i++)if(Q.A[i]){for(unsigned j=i+1;j<4*r;j++)if(Q.A[j]>>i&1)Q.A[j]^=Q.A[i];}
  for(unsigned i=0;i<4*r;i++)if(Q.A[i]){e|=W(Q.A[i])<<out;out+=4*r;}
  best=std::min(best,e);
 }
 memo[z]=best;return best;
}
struct Hash{std::size_t operator()(V128 v) const{return std::size_t(W(v)^(W(v>>64)*0x9e3779b97f4a7c15ULL));}};
std::unordered_map<V128,V128,Hash> memo5;
V128 canon5(const Five&X){
 V128 z=0;for(unsigned i=0;i<5;i++)z|=V128(X[i])<<(16*i);if(auto p=memo5.find(z);p!=memo5.end())return p->second;
 std::vector<unsigned> R,C;Lin L,P;
 for(unsigned i=0;i<4;i++){unsigned x=0;for(unsigned j=0;j<5;j++)x|=((X[j]>>(4*i))&15)<<(4*j);if(L.add(x))R.push_back(i);}
 for(unsigned c=0;c<4;c++){unsigned x=0;for(unsigned i=0;i<R.size();i++)for(unsigned j=0;j<5;j++)if(X[j]>>(4*R[i]+c)&1)x|=1<<(4*j+i);if(P.add(x))C.push_back(c);}
 bool transp=R.size()>C.size();if(transp)std::swap(R,C);
 unsigned r=R.size(), t=C.size();if(!r)return 0;if(r>3)return ~V128(0);
 std::vector<std::array<unsigned,5>> v;
 for(unsigned j=0;j<t;j++){
  std::array<unsigned,5>a{};for(unsigned i=0;i<r;i++)for(unsigned e=0;e<5;e++){const unsigned k=transp?4*C[j]+R[i]:4*R[i]+C[j];if(X[e]>>k&1)a[e]|=1<<i;}
  v.push_back(a);
 }
 V128 best=~V128(0);
 for(const auto&A:rc3::GL[r]){
  Lin Q;
  for(auto a:v){unsigned x=0;for(unsigned j=0;j<5;j++)x|=rc3::linear(A,a[j])<<(r*j);Q.add(x);}
  assert(Q.r==t);
  V128 e=(transp?1:0)|(r<<1)|(t<<4);unsigned out=7;
  for(unsigned i=0;i<5*r;i++)if(Q.A[i]){for(unsigned j=i+1;j<5*r;j++)if(Q.A[j]>>i&1)Q.A[j]^=Q.A[i];}
  for(unsigned i=0;i<5*r;i++)if(Q.A[i]){e|=V128(Q.A[i])<<out;out+=5*r;}
  best=std::min(best,e);
 }
 memo5[z]=best;return best;
}
std::array<std::array<std::unordered_set<V128,Hash>,49>,3> atlas5;
std::array<std::array<std::unordered_set<W>,7>,3> atlas;
void atlas4(const std::array<std::string,3>& files){
 unsigned total=0;
 for(const auto &file:files){std::ifstream I(file);std::string line,tag;
  while(std::getline(I,line)){
   std::istringstream V(line);V>>tag;if(tag!="tensor")continue;
   unsigned s,t;V>>s>>t;std::array<unsigned,7>M;for(auto& u:M)V>>u;++total;
   for(auto &J:rc3::spaces[t]){
    std::array<U,7>X{};
    for(unsigned e=0;e<7;e++)for(unsigned i=0;i<s;i++)for(unsigned j=0;j<J.size();j++)X[e]|=rc3::parity(((M[e]>>(i*t))&((1u<<t)-1))&J[j])<<(4*i+j);
    for(unsigned k=0;k<3;k++){
     auto L=rc3::Lines[k];if(!rc3::covered(k,{X[L[0]],X[L[1]],X[L[2]]}))continue;
     for(unsigned o=0;o<7;o++)if(std::find(L.begin(),L.end(),o)==L.end()){
      atlas[k][o].insert(canon({X[L[0]],X[L[1]],X[L[2]],X[o]}));
      for(unsigned p=o+1;p<7;p++)if(std::find(L.begin(),L.end(),p)==L.end())atlas5[k][7*o+p].insert(canon5({X[L[0]],X[L[1]],X[L[2]],X[o],X[p]}));
     }
    }
   }
  }
 }
 std::cerr<<"rank3 source profiles "<<total<<" four-leaf classes";
 for(auto &K:atlas)for(auto &S:K)if(!S.empty()){std::cerr<<' '<<S.size();assert(!S.count(~W(0)));}
 std::cerr<<" five-leaf classes";for(auto &K:atlas5)for(auto &S:K)if(!S.empty()){std::cerr<<' '<<S.size();assert(!S.count(~V128(0)));}
 std::cerr<<'\n';
}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 const std::array<std::string,3> file{"strassen_nested_quota3_rank3_outer_profile_wide_r1.txt","strassen_nested_quota3_rank3_outer_profile_wide_r2.txt","strassen_nested_quota3_rank3_outer_profile_wide_r3.txt"};
 rc3::load(file);atlas4(file);
 std::array<unsigned,7> outer;for(auto &c:outer){unsigned a,b;std::cin>>a>>b>>c;}unsigned n;std::cin>>n;assert(n==36);
 std::array<std::array<unsigned,7>,36>C;
 std::array<std::array<U,128>,36>M;
 for(unsigned g=0;g<n;g++){
  std::array<U,7>B;for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;B[i]=rc3::mat(a,b);C[g][i]=c;}
  for(unsigned x=0;x<128;x++){U z=0;for(unsigned i=0;i<7;i++)if(x>>i&1)z^=B[i];M[g][x]=z;}
 }
 std::map<unsigned,std::vector<unsigned>> codes;unsigned nc;std::cin>>nc;assert(nc==5);for(unsigned j=0;j<nc;j++){unsigned c,nc;std::cin>>c>>nc;auto &T=codes[c];for(unsigned v=0;v<nc;v++){unsigned u;std::cin>>u;assert(__builtin_popcount(u)==3);T.push_back(u);}}
 unsigned i;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,b0=0,b1=0,b2=0,no=0,yes=0,blocks5=0;
 while(std::cin>>i>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  W cand,r4;unsigned ns;std::cin>>cand>>r4>>ns;assert(cand&&ns);
  std::vector<std::pair<unsigned,std::vector<W>>> charts;W union0=0;
  for(unsigned j=0;j<ns;j++){
   unsigned c,n;std::cin>>c>>n;std::vector<W> U(n);
   for(W &u:U){std::cin>>u;for(unsigned j=0;j<codes.at(c).size();j++)union0|=W(1)<<(u>>(5*j)&31);}
   charts.emplace_back(c,std::move(U));
  }
  assert(!(union0&~cand) && !(union0&1));cand=union0;
  unsigned q=0;while(q<3&&rc3::Lines[q]!=E)++q;assert(q<3);
  std::vector<unsigned> O;for(unsigned e=0;e<7;e++)if(__builtin_popcount(foot[e])==1)O.push_back(e);assert(O.size()==2);
  Lin H;for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(rc3::mat(outer[e],__builtin_ctz(p)),1<<H.r);assert(H.r==5);
  std::array<std::array<std::vector<U>,128>,3>L;
  std::array<std::vector<unsigned>,3>cols;
  for(unsigned e=0;e<3;e++){
   std::vector<unsigned> idx;
   for(unsigned p=foot[E[e]];p;p&=p-1){const auto j=__builtin_ctz(p);unsigned k=0;while(k<7&&C[g[e]][k]!=j)++k;assert(k<7);idx.push_back(k);cols[e].push_back(H.get(rc3::mat(outer[E[e]],j)));}
   for(unsigned w=0;w<128;w++){
    unsigned z=0;for(unsigned j=0;j<idx.size();j++)z|=(w>>idx[j]&1)<<j;
    L[e][z].push_back(M[g[e]][w]);
   }
  }
  std::array<std::array<std::array<std::vector<U>,2>,36>,2> D;
  std::array<W,2> options{};std::array<unsigned,2> output{};
  for(unsigned e=0;e<2;e++){
   const unsigned p=__builtin_ctz(foot[O[e]]);output[e]=H.get(rc3::mat(outer[O[e]],p));
   for(unsigned g=0;g<36;g++){
    unsigned j=0;while(j<7&&C[g][j]!=p)++j;if(j==7)continue;options[e]|=W(1)<<g;
    for(unsigned w=0;w<128;w++)D[e][g][w>>j&1].push_back(M[g][w]);
   }
  }
  std::array<std::array<std::map<U,W>,2>,2> N;
  for(unsigned e=0;e<2;e++)for(unsigned j=0;j<36;j++)for(unsigned s=0;s<2;s++)for(U w:D[e][j][s])N[e][s][w]|=W(1)<<j;
  std::array<std::array<W,36>,32> masks{};
  const auto &F5=atlas5[q][7*O[0]+O[1]];assert(!F5.empty());
  for(W v=cand;v;v&=v-1){
   const unsigned p=__builtin_ctzll(v);assert(0<p&&p<32);
   std::array<unsigned,3> sel{};
   for(unsigned e=0;e<3;e++)for(unsigned j=0;j<cols[e].size();j++)sel[e]|=(__builtin_popcount(p&cols[e][j])&1)<<j;
   if(!(sel[0]||sel[1]||sel[2])){for(W q=options[0];q;q&=q-1)masks[p][__builtin_ctzll(q)]=options[1];continue;}
   const unsigned u=__builtin_popcount(p&output[0])&1,v0=__builtin_popcount(p&output[1])&1;
   W open=options[0];
   for(U x:L[0][sel[0]])for(U y:L[1][sel[1]])for(U z:L[2][sel[2]]){
    ++b0;if(!rc3::covered(q,{x,y,z}))continue;
    std::array<std::vector<std::pair<U,W>>,2>P;
    for(auto [w,m]:N[0][u])if(m&open){++b1;if(atlas[q][O[0]].count(canon({x,y,z,w})))P[0].emplace_back(w,m);}
    if(P[0].empty())continue;
    W want=0;for(auto [w,m]:P[0])for(W q=m&open;q;q&=q-1)want|=options[1]&~masks[p][__builtin_ctzll(q)];
    for(auto [w,m]:N[1][v0])if(m&want){++b1;if(atlas[q][O[1]].count(canon({x,y,z,w})))P[1].emplace_back(w,m);}
    for(auto [r,m]:P[0])for(auto [s,n]:P[1]){
     bool any=false;for(W q=m&open;q;q&=q-1)if(n&~masks[p][__builtin_ctzll(q)]){any=true;break;}
     if(!any)continue;
     ++blocks5;if(!F5.count(canon5({x,y,z,r,s})))continue;
     for(W q=m&open;q;q&=q-1){const auto j=__builtin_ctzll(q);masks[p][j]|=n;if(masks[p][j]==options[1])open&=~(W(1)<<j);}
     if(!open)goto done;
    }
   }
   done:++b2;
  }
  for(auto [code,L]:charts){
   const auto &T=codes.at(code);std::cout<<i<<' '<<g[0]<<' '<<g[1]<<' '<<g[2]<<' '<<code;
   for(W enc:L){
    ++total;bool ok=false;
    for(W gg=options[0];gg;gg&=gg-1){const auto g=__builtin_ctzll(gg);W H=options[1];for(unsigned j=0;j<T.size();j++)H&=masks[enc>>(5*j)&31][g];if(H){ok=true;break;}}
    if(ok){std::cout<<' '<<enc;++yes;}else ++no;
   }
   std::cout<<'\n';
  }
  if(memo.size()>5000000)memo.clear();if(memo5.size()>2000000)memo5.clear();
 }
 std::cerr<<"maps "<<total<<" block scans "<<b0<<" exact four-leaf projection checks "<<b1<<" exact five-leaf joins "<<blocks5<<" covariance charts "<<b2<<" negative "<<no<<" positive "<<yes<<'\n';
}
