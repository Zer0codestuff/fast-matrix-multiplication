#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 unsigned get(unsigned x) const {unsigned y=0;while(x){unsigned i=31-__builtin_clz(x);assert(A[i]);x^=A[i];y^=T[i];}return y;}
};
U dy(unsigned a,unsigned b){U z=0;for(;a;a&=a-1)z|=b<<(4*__builtin_ctz(a));return z;}
using Blocks=std::array<U,7>;
using G7=std::array<W,7>;
static constexpr unsigned LL[3][3]={{0,1,5},{0,2,3},{0,4,6}};
struct Line {unsigned mode;std::array<W,36> H{};W opt=0;
 bool fit(const G7&V) const {
  for(W g=V[LL[mode][1]]&opt;g;g&=g-1)
   if(H[__builtin_ctzll(g)]&V[LL[mode][2]])return true;
  return false;
 }
};
struct Choice {
 unsigned g;std::vector<Line>A;
 bool fit(const G7&V)const {
  if(!(V[0]>>g&1))return false;
  for(const auto &l:A)if(!l.fit(V))return false;
  return true;
 }
};
struct Chart {
 unsigned id;W orig,pending;std::vector<Choice>A;
 bool fit(const G7&V)const{for(const auto &c:A)if(c.fit(V))return true;return false;}
};
struct Loc {
 std::vector<W> O;std::vector<std::array<W,36>> rules;
};
struct Geom {
 unsigned id;W pending;Blocks f;std::array<unsigned,7>order;std::array<Loc,7> loc;std::vector<Chart> R;
};
int main(int argc,char **argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);assert(argc==4);
 std::array<unsigned,7>C;for(auto &u:C){unsigned a,b;std::cin>>a>>b>>u;}
 unsigned ng;std::cin>>ng;assert(ng==36);
 std::array<std::array<unsigned,7>,36>E;
 std::array<std::array<U,128>,36>M{};
 std::array<U,65536>I{};std::vector<U> V;
 for(unsigned g=0;g<ng;g++){
  std::array<U,7>D;
  for(unsigned j=0;j<7;j++){unsigned a,b;std::cin>>a>>b>>E[g][j];D[j]=dy(a,b);}
  for(unsigned q=1;q<128;q++) M[g][q]=M[g][q&(q-1)]^D[__builtin_ctz(q)];
  for(U x:M[g])if(!I[x]){I[x]=V.size()+1;V.push_back(x);}
 }
 std::vector<W> gmem(V.size()+1);
 for(unsigned g=0;g<ng;g++)for(U x:M[g])gmem[I[x]]|=W(1)<<g;
 std::vector<Geom>S;unsigned id,n;Blocks f;
 while(std::cin>>id>>n){
  for(U &u:f)std::cin>>u;
  Geom Y{id,0,f};
  for(unsigned j=0;j<n;j++){
   Chart C;unsigned nc;std::cin>>C.id>>C.orig>>nc;assert(C.orig&&nc&&!(C.orig&1));
   C.pending=C.orig;Y.pending|=C.orig;
   for(unsigned k=0;k<nc;k++){
    Choice Q;unsigned nl;std::cin>>Q.g>>nl;assert(Q.g<36&&1<=nl&&nl<=2);
    for(unsigned m=0;m<nl;m++){
     Line T;unsigned np;std::cin>>T.mode>>np;assert(T.mode<3&&np);
     for(unsigned o=0;o<np;o++){unsigned h,k;std::cin>>h>>k;assert(h<36&&k<36);T.H[h]|=W(1)<<k;T.opt|=W(1)<<h;}
     Q.A.push_back(T);
    }
    C.A.push_back(Q);
   }
   Y.R.push_back(C);
  }
  Lin B;std::array<std::vector<unsigned>,7> cols;
  for(unsigned e=0;e<7;e++)for(unsigned s=f[e];s;s&=s-1)B.add(dy(C[e],__builtin_ctz(s)),1u<<B.r);
  assert(B.r==6);
  for(unsigned e=0;e<7;e++)for(unsigned s=f[e];s;s&=s-1)cols[e].push_back(B.get(dy(C[e],__builtin_ctz(s))));
  for(unsigned e=0;e<7;e++){
   Y.order[e]=e;Y.loc[e].O.resize(V.size()+1);Y.loc[e].rules.resize(V.size()+1);std::array<W,128> eval{};
   for(unsigned p=1;p<64;p++){
    unsigned v=0;for(unsigned j=0;j<cols[e].size();j++)v|=(__builtin_popcount(p&cols[e][j])&1)<<j;
    eval[v]|=W(1)<<p;
   }
   for(unsigned g=0;g<ng;g++){
    std::vector<unsigned> pick;
    for(unsigned s=f[e];s;s&=s-1){
     const unsigned b=__builtin_ctz(s);unsigned j=0;while(j<7&&E[g][j]!=b)++j;
     pick.push_back(j);
    }
    if(std::find(pick.begin(),pick.end(),7)!=pick.end())continue;
    for(unsigned q=0;q<128;q++){
     unsigned v=0;for(unsigned j=0;j<pick.size();j++)v|=(q>>pick[j]&1)<<j;
     unsigned ind=I[M[g][q]];assert(!Y.loc[e].rules[ind][g]);
     Y.loc[e].O[ind]|=eval[v];Y.loc[e].rules[ind][g]=eval[v];
    }
   }
  }
  std::sort(Y.order.begin(),Y.order.end(),[&](unsigned a,unsigned b){
   unsigned x=0,y=0;for(W v:Y.loc[a].O)x+=__builtin_popcountll(v);for(W v:Y.loc[b].O)y+=__builtin_popcountll(v);return x<y;
  });
  S.push_back(std::move(Y));
 }
 W cases=0,accepted=0,joins=0,chart_checks=0;
 for(unsigned j=1;j<=3;j++){
  std::ifstream R(argv[j]);Blocks x;W n=0,r=0;
  while(R>>x[0]>>x[1]>>x[2]>>x[3]>>x[4]>>x[5]>>x[6]){
   ++n;unsigned local=0;
   bool native=true;for(U &u:x){u=I[u];if(!u)native=false;}
   if(!native){assert(j==1);continue;}
   for(auto &Y:S){W h=Y.pending;if(!h)continue;++cases;
    for(unsigned e:Y.order){h&=Y.loc[e].O[x[e]];if(!h)break;}
    if(!h)continue;
    bool again=false;
    for(;h;h&=h-1){
     const unsigned p=__builtin_ctzll(h);const W pbit=W(1)<<p;
     G7 V{};bool built=false;
     for(auto &C:Y.R)if(C.pending&pbit){
      ++chart_checks;
      if(!built){
       for(unsigned e=0;e<7;e++)for(W g=gmem[x[e]];g;g&=g-1){
        const unsigned k=__builtin_ctzll(g);
        if(Y.loc[e].rules[x[e]][k]&pbit)V[e]|=W(1)<<k;
       }
       assert(std::all_of(V.begin(),V.end(),[](W w){return w;}));built=true;++joins;
      }
      if(C.fit(V)){C.pending^=pbit;again=true;++r;++local;}
     }
    }
    if(again){Y.pending=0;for(const auto &C:Y.R)Y.pending|=C.pending;}
   }
   accepted+=!!local;
  }
  static constexpr W count[]={0,2069925,8292240,2510964};
  std::cerr<<argv[j]<<" scanned "<<n<<" new geometry/signature/words "<<r<<'\n';
  assert(n==count[j]);
  for(const auto &Y:S)for(const auto &C:Y.R)std::cerr<<"rank stage "<<j<<' '<<Y.id<<' '<<C.id<<' '<<(C.orig^C.pending)<<'\n';
 }
 for(const auto &Y:S)for(const auto &C:Y.R)std::cout<<Y.id<<' '<<C.id<<' '<<C.orig<<' '<<(C.orig^C.pending)<<'\n';
 std::cerr<<"geometry intersections "<<cases<<" at least one new word "<<accepted<<" gauge joins "<<joins<<" chart checks "<<chart_checks<<'\n';
}
