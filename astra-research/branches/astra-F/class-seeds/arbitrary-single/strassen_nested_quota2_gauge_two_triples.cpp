// Exhaust q=2 with two exterior three-point classes, third class size one, two, or three.
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;using X=__uint128_t;using Q=std::array<W,3>;using Leaf=std::array<U,7>;
struct Hash {size_t operator()(Q x)const{W a=x[0]^(x[1]*0xa0761d6478bd642fULL)^(x[2]*0xe7037ed1a0b428dbULL);a^=a>>29;return (a*0x2127599bf4325c37ULL)^(a>>47);}};
struct Pt{unsigned a,b;};
struct Unit {unsigned n;std::array<Pt,3>t; Leaf rep;std::array<Leaf,2>dif;std::array<W,7>g;};
struct Zero{unsigned idx,g,e;};
using InnerMap=std::array<std::array<unsigned,4>,2>;
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> word{};
std::array<std::array<U,65536>,36> residue{};
std::array<std::array<unsigned char,16>,16>D{};
std::array<std::array<U,16>,16>Miss{};
Q move_class(const Q&q,const InnerMap&M){
 Q B{};
 for(unsigned i=0;i<16;i++){
   unsigned g=9*i,u=g>>6,v=g&63;
   W x=q[u]>>v;if(v>55)x|=q[u+1]<<(64-v);x&=511;
   unsigned A=M[0][i/4],B0=M[1][i%4];
   while(A){unsigned a=__builtin_ctz(A);A&=A-1;unsigned c=B0;while(c){unsigned b=__builtin_ctz(c);c&=c-1;
     unsigned h=9*(4*a+b),t=h>>6,r=h&63;B[t]^=x<<r;if(r>55)B[t+1]^=x>>(64-r);
   }}
 }
 return B;
}
Leaf blocks(Pt p){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  const unsigned a=p.a>>(4*i)&15,b=p.b>>(4*j)&15;
  unsigned w=D[a][b];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
Unit unit(unsigned n,std::array<Pt,3>T){
 Unit S{};S.n=n;S.t=T;S.rep=blocks(T[0]);S.g.fill(members[0]);
 for(unsigned i=1;i<n;i++){
   auto Q=blocks(T[i]);for(unsigned k=0;k<7;k++){S.dif[i-1][k]=S.rep[k]^Q[k];S.g[k]&=members[S.dif[i-1][k]];}
 }
 return S;
}
std::vector<Unit> singleton(Q q){
 std::array<std::array<U,4>,4>R{};unsigned u=4;
 for(unsigned i=0;i<16;i++){
   const unsigned p=9*i,a=p>>6,b=p&63;
   W x=q[a]>>b;if(b>55)x|=q[a+1]<<(64-b);x&=511;
   R[i/4][i%4]=x;if(x&&u==4)u=i/4;
 }
 if(u==4)std::abort();std::set<std::pair<unsigned,unsigned>>S;
 for(unsigned a=1;a<16;a++){
  std::array<std::vector<unsigned>,4>B;
  for(unsigned j=0;j<4;j++)for(unsigned b=0;b<16;b++)if(Miss[a][b]==R[u][j])B[j].push_back(b);
  for(unsigned b:B[0])for(unsigned c:B[1])for(unsigned d:B[2])for(unsigned e:B[3]){
   const std::array<unsigned,4> T{b,c,d,e};std::array<std::vector<unsigned>,4>A;
   A[u].push_back(a);
   for(unsigned i=0;i<4;i++)if(i!=u)for(unsigned x=0;x<16;x++){
    bool ok=true;for(unsigned j=0;j<4;j++)if(Miss[x][T[j]]!=R[i][j]){ok=false;break;}
    if(ok)A[i].push_back(x);
   }
   for(unsigned f:A[0])for(unsigned g:A[1])for(unsigned h:A[2])for(unsigned k:A[3])S.emplace(f+(g<<4)+(h<<8)+(k<<12),b+(c<<4)+(d<<8)+(e<<12));
  }
 }
 std::vector<Unit>L;for(auto [a,b]:S)L.push_back(unit(1,{Pt{a,b},Pt{},Pt{}}));return L;
}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=4)return 1;
 const unsigned size=std::stoul(argv[3]);if(size<1||size>3)return 2;
 std::array<U,16>P{};std::array<unsigned,16>idx{};std::array<Pt,7>F;
 for(unsigned i=0;i<7;i++){
   unsigned a,b;if(!(std::cin>>a>>b))return 3;F[i]={a,b};U x=mat(a,b);unsigned y=1<<i;
   while(x){unsigned h=31-__builtin_clz(x);if(!P[h]){P[h]=x;idx[h]=y;break;}x^=P[h];y^=idx[h];}
   if(!x)return 4;
 }
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  U x=mat(a,b);unsigned y=0;
  for(int j=15;j>=0;j--)if((x>>j&1)&&P[j]){x^=P[j];y^=idx[j];}D[a][b]=y;
  unsigned mask=0,k=0;for(unsigned j=0;j<16;j++)if(!P[j])mask|=((x>>j&1)<<k++);if(k!=9)return 5;Miss[a][b]=mask;
 }
 unsigned n;std::cin>>n;if(n!=36)return 6;
 for(unsigned u=0;u<n;u++){
  std::array<U,7>X;for(U&t:X)std::cin>>t;
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=X[j];if(members[x]>>u&1)return 7;members[x]|=W(1)<<u;word[u][x]=q;}
  U P0[16]={};for(U z:X){while(z){unsigned i=31-__builtin_clz(z);if(!P0[i]){P0[i]=z;break;}z^=P0[i];}if(!z)return 8;}
  for(unsigned a=0;a<65536;a++){
   U z=a;for(int j=15;j>=0;j--)if((z>>j&1)&&P0[j])z^=P0[j];unsigned q=0,k=0;for(unsigned j=0;j<16;j++)if(!P0[j])q|=((z>>j&1)<<k++);if(k!=9)return 9;residue[u][a]=q;
  }
 }
 std::vector<InnerMap> moves;for(InnerMap U;std::cin>>U[0][0];){for(unsigned j=1;j<4;j++)std::cin>>U[0][j];for(unsigned j=0;j<4;j++)std::cin>>U[1][j];moves.push_back(U);}if(moves.size()!=6)return 10;
 auto store_zero=[&](Unit&S){
   int e=-1;unsigned p=0;for(unsigned i=0;i<7;i++)if(S.rep[i]){e=i;++p;}
   if(p!=1)std::abort();for(unsigned i=0;i<7;i++)if(int(i)!=e&&(S.dif[0][i]||S.dif[1][i]))return -1;
   for(unsigned j=0;j<S.n;j++)S.g[e]&=~members[blocks(S.t[j])[e]];
   if(!S.g[e])return -1;return e;
 };
 // Triple-anchor groups, including the separately enumerated inside-relaxed class.
 std::map<Q,std::vector<Unit>>G;std::ifstream T(argv[1]);Q q;std::array<Pt,3>pts;std::array<W,7>allow;
 while(T>>q[0]>>q[1]>>q[2]>>pts[0].a>>pts[0].b>>pts[1].a>>pts[1].b>>pts[2].a>>pts[2].b){
    for(W&x:allow)T>>x;
    Unit A=unit(3,pts);if(q==Q{}&&store_zero(A)<0)return 11;if(A.g!=allow)return 12;G[q].push_back(A);
 }
 std::vector<Q>Keys;std::unordered_map<Q,unsigned,Hash>M;
 for(auto&[q,v]:G){M[q]=Keys.size();Keys.push_back(q);}
 std::vector<std::vector<unsigned>>action;
 for(const auto&m:moves){std::vector<unsigned>A;std::vector<bool>seen(Keys.size());
   for(const auto&q:Keys){auto r=M.find(move_class(q,m));if(r==M.end()||seen[r->second]||G.at(q).size()!=G.at(r->first).size())return 13;A.push_back(r->second);seen[r->second]=true;}
   action.push_back(std::move(A));
 }
 // Other two-point groups (for k=8), complete rank-two pair atlas.
 std::map<Q,std::vector<Unit>>G2;std::vector<Unit>Z0;
 if(size==2){
  std::ifstream I(argv[2]);unsigned a,b,c,d;
  while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){
   auto A=unit(2,{Pt{a,b},Pt{c,d},Pt{}});if(q==Q{}){if(store_zero(A)>=0)Z0.push_back(A);}else G2[q].push_back(A);
  }
 }else if(size==3)Z0=G.at(Q{});
 else {
  auto kron=[](unsigned a,unsigned b){unsigned x=0;for(unsigned j=0;j<4;j++)if(b>>j&1)x|=a<<(4*j);return x;};
  for(auto a:F)for(unsigned x=1;x<16;x++)for(unsigned y=1;y<16;y++){
   auto A=unit(1,{Pt{kron(a.a,x),kron(a.b,y)},Pt{},Pt{}});if(store_zero(A)>=0)Z0.push_back(A);
  }
 }
 std::vector<std::vector<Zero>>index(7*36*512);W slots=0;
 auto route=[](unsigned e,unsigned g,unsigned q){return (e*36+g)*512+q;};
 for(unsigned i=0;i<Z0.size();i++){
  auto &A=Z0[i];unsigned e=0;while(!A.rep[e])++e;
  for(W u=A.g[e];u;u&=u-1){unsigned g=__builtin_ctzll(u),z=residue[g][A.rep[e]];if(!z)return 14;index[route(e,g,z)].push_back({i,g,e});++slots;}
 }
 std::cerr<<"triple classes "<<Keys.size()<<" zero lookup "<<Z0.size()<<' '<<slots<<'\n';
 W orbits=0,base=0,two=0,three=0,valid=0,rich=0,b0=0,b1=0,thin=0;std::array<W,128>hist{};
 auto finish=[&](const Unit&A,const Unit&B,const Unit&C,const std::array<W,7>&K,const Leaf&E){
  ++valid;
  X rows=0;
  for(unsigned i=0;i<7;i++)for(W v=K[i];v;v&=v-1){
    const auto &W0=word[__builtin_ctzll(v)];
    std::array<unsigned,7>M;unsigned n=0,w=0;
    for(auto T:std::array<const Unit*,3>{&A,&B,&C})for(unsigned j=0;j+1<T->n;j++)M[n++]=W0[T->dif[j][i]];
    M[n++]=W0[E[i]];if(n!=size+4)std::abort();
    for(unsigned j=0;j<n;j++)w|=M[j];
    while(w){unsigned h=__builtin_ctz(w);w&=w-1;unsigned r=0;for(unsigned j=0;j<n;j++)r|=((M[j]>>h)&1)<<j;rows|=X(1)<<r;}
  }
  unsigned count=__builtin_popcountll(W(rows))+__builtin_popcountll(W(rows>>64));++hist[count];
  if(count<size+7)return;++rich;
  if(rich<=100000){for(const auto&t:std::array<const Unit*,3>{&A,&B,&C})for(unsigned i=0;i<t->n;i++)std::cout<<t->t[i].a<<' '<<t->t[i].b<<' ';for(auto v:K)std::cout<<v<<' ';std::cout<<count<<'\n';}
 };
 auto linekey=[](unsigned a,unsigned b){if(a>b)std::swap(a,b);return (W(a)<<32)|b;};
 std::set<W>seen;
 for(unsigned i=0;i<Keys.size();i++)for(unsigned j=i;j<Keys.size();j++){
   if(Keys[i]==Q{}&&Keys[j]==Q{})continue;const W key=linekey(i,j);
   if(!seen.insert(key).second)continue;
   std::vector<W> orbit{key};for(unsigned h=0;h<orbit.size();h++){
     unsigned a=orbit[h]>>32,b=unsigned(orbit[h]);for(auto&f:action){W w=linekey(f[a],f[b]);if(seen.insert(w).second)orbit.push_back(w);}
   }
   if(216%orbit.size())return 15;base+=orbit.size();++orbits;
   const Q t={Keys[i][0]^Keys[j][0],Keys[i][1]^Keys[j][1],Keys[i][2]^Keys[j][2]};
   const std::vector<Unit>*C=nullptr;std::vector<Unit>C1;
   if(t!=Q{}){
      if(size==1){C1=singleton(t);C=&C1;if(!C1.empty())++thin;}
      if(size==2){auto k=G2.find(t);if(k!=G2.end())C=&k->second;}
      if(size==3){auto k=G.find(t);if(k!=G.end())C=&k->second;}
      if(!C||C->empty())continue;++b1;
   }else ++b0;
   auto&A0=G.at(Keys[i]);auto&B0=G.at(Keys[j]);
   for(unsigned a=0;a<A0.size();a++)for(unsigned b=0;b<(i==j?a:B0.size());b++){
    const Unit&A=A0[a],&B=B0[b];
    std::array<W,7>J{},V{};Leaf X0{};bool ok=true;unsigned e0=0;
    for(unsigned i=0;i<7;i++){
      J[i]=A.g[i]&B.g[i];if(!J[i]){ok=false;break;}X0[i]=A.rep[i]^B.rep[i];V[i]=J[i]&members[X0[i]];
      if(!V[i])e0|=1<<i;
    }
    if(!ok||(!C&&__builtin_popcount(e0)>1))continue;++two;
    if(C){
     for(const Unit&T:*C){
       std::array<W,7>K;Leaf E{};bool ok=true;
       for(unsigned i=0;i<7;i++){K[i]=J[i]&T.g[i];if(!K[i]){ok=false;break;}}
       if(!ok)continue;++three;
       for(unsigned i=0;i<7;i++){E[i]=X0[i]^T.rep[i];K[i]&=members[E[i]];if(!K[i]){ok=false;break;}}
       if(ok)finish(A,B,T,K,E);
     }
    }else{
     for(unsigned e=0;e<7;e++)if(!e0||e0==(1u<<e)){
      W w=J[e]&~members[X0[e]];
      while(w){unsigned g=__builtin_ctzll(w);w&=w-1;
       unsigned z=residue[g][X0[e]];if(!z)return 16;
       for(const Zero&t:index[route(e,g,z)]){
        const Unit &C=Z0[t.idx];auto K=V;auto E=X0;K[e]=W(1)<<g;E[e]^=C.rep[e];
        if(!(members[E[e]]&K[e]))return 17;++three;
        finish(A,B,C,K,E);
       }
      }
     }
    }
   }
 }
 std::cerr<<"end "<<size<<' '<<base<<' '<<orbits<<' '<<b0<<' '<<b1<<' '<<thin<<' '<<two<<' '<<three<<' '<<valid<<' '<<rich<<" hist";
 for(unsigned i=0;i<128;i++)if(hist[i])std::cerr<<' '<<i<<':'<<hist[i];std::cerr<<'\n';
}
