#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <set>
#include <functional>
#include <vector>
using U=uint16_t;using W=uint64_t;using X=__uint128_t;
unsigned ctz(X x){assert(x);return W(x)?__builtin_ctzll(W(x)):64+__builtin_ctzll(W(x>>64));}
unsigned cnt(X x){return __builtin_popcountll(W(x))+__builtin_popcountll(W(x>>64));}
X B(unsigned j){return X(1)<<j;}
struct Lin{std::array<U,10>A{},T{};unsigned r=0;
 bool add(U x,U y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<U,U>get(U x)const{U y=0;for(int z=9;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
struct Code{
 unsigned id,m,w2,w3,w4;
 std::vector<unsigned> low,V;
 std::array<unsigned,10> dual{};
 std::vector<std::pair<unsigned,std::vector<unsigned>>> faces;
 std::array<std::vector<std::pair<unsigned,unsigned>>,7> short1,sym;
 std::array<std::array<unsigned char,128>,128> maxD2{};
 unsigned topD2=0;
 std::array<std::vector<std::pair<unsigned,unsigned>>,7>cons;
};
int main(int argc,char **argv){
 const W budget=argc>1?std::stoull(argv[1]):100000;assert(budget>0);
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n;std::cin>>n;std::vector<Code>C(n);assert(n==28);
 for(auto &c:C){
  std::cin>>c.id>>c.m>>c.w2>>c.w3>>c.w4;unsigned r=0;c.V.push_back(0);
  Lin h;for(unsigned i=0;i<7;i++){unsigned a;std::cin>>a;assert(h.add(a));for(unsigned j=0,k=c.V.size();j<k;j++)c.V.push_back(a^c.V[j]);}
  unsigned nu=c.w2+c.w3+c.w4;for(unsigned i=0;i<nu;i++){unsigned a;std::cin>>a;c.low.push_back(a);assert(!h.get(a).first);}
  Lin D;if(c.w2)D.add(c.low[0],1);
  while(D.r<7){
   int best=-1;unsigned choice=0;
   for(unsigned u:c.V)if(D.get(u).first){
    auto E=D;E.add(u);
    int s=0;for(unsigned j=0;j<c.low.size();j++)if(!E.get(c.low[j]).first)s+=(j<c.w2?4:j<c.w2+c.w3?2:1);
    if(s>best){best=s;choice=u;}
   }
   assert(D.add(choice,1u<<D.r));
  }
  for(unsigned j=0;j<c.low.size();j++){
   const unsigned p=D.get(c.low[j]).second;assert(p);
   c.cons[31-__builtin_clz(p)].push_back({p,j<c.w2?0:j<c.w2+c.w3?1:2});
  }
  std::array<unsigned,10> labels;for(unsigned &u:labels)std::cin>>u;
  std::array<std::vector<unsigned>,8> groups;for(unsigned i=0;i<10;i++)groups[labels[i]].push_back(i);
  std::array<unsigned,7> stdw{};for(unsigned i=0;i<7;i++){
   for(unsigned u:c.V)if(D.get(u).second==1u<<i){stdw[i]=u;break;}
   assert(stdw[i]);
  }
  std::set<std::pair<unsigned,unsigned>> cuts;
  for(unsigned a=1;a<8;a++)for(unsigned b=1;b<8;b++)for(unsigned e=1;e<8;e++){
   if(a==b||e==a||e==b||e==(a^b))continue;
   std::array<unsigned,8>M{0,a,b,a^b,e,a^e,b^e,a^b^e};bool ok=true;
   for(unsigned u=1;u<8;u++)ok&=groups[u].size()==groups[M[u]].size();
   if(!ok)continue;
   std::array<unsigned,10> P{};
   auto setP=[&](auto &self,unsigned u)->void{
    if(u==8){
     for(unsigned j=0;j<7;j++){
      unsigned v=0;for(unsigned p=stdw[j];p;p&=p-1)v|=1u<<P[__builtin_ctz(p)];
      auto [r,w]=D.get(v);assert(!r&&w);
      if(w!=(1u<<j)){cuts.emplace(1u<<j,w);break;}
     }
     return;
    }
    auto Q=groups[M[u]];
    do{for(unsigned j=0;j<Q.size();j++)P[groups[u][j]]=Q[j];self(self,u+1);}while(std::next_permutation(Q.begin(),Q.end()));
   };
   setP(setP,1);
  }
  for(auto [u,v]:cuts)c.sym[31-__builtin_clz(u|v)].emplace_back(u,v);
  // h is the original code basis above with zero tags; recover that basis from its insertion order c.V.
  Lin Orig;for(unsigned j=0;j<7;j++)assert(Orig.add(c.V[1u<<j],1u<<j));
  Lin Change;
  for(unsigned j=0;j<7;j++){auto [e,u]=D.get(c.V[1u<<j]);assert(!e&&u);assert(Change.add(u,1u<<j));}
  std::array<unsigned,7>M{};
  for(unsigned j=0;j<7;j++){auto [e,u]=Change.get(1u<<j);assert(!e&&u);M[j]=u;}
  auto dual=[&](unsigned u){
   unsigned z=0;for(unsigned j=0;j<7;j++)z|=(__builtin_popcount(u&M[j])&1)<<j;return z;
  };
  for(unsigned j=0;j<10;j++){
   unsigned u=0;for(unsigned k=0;k<7;k++)u|=((c.V[1u<<k]>>j)&1)<<k;
   c.dual[j]=dual(u);
  }
  std::array<unsigned,128>Dmax{};
  unsigned nr;std::cin>>nr;
  while(nr--){
   unsigned d,r;std::cin>>d>>r;std::vector<unsigned> U(r);for(unsigned &u:U){std::cin>>u;u=dual(u);}
   if(r==1)for(unsigned p=1;p<128;p++)if(__builtin_popcount(p&U[0])&1)Dmax[p]=std::max(Dmax[p],d);
   if(r==2){
    c.topD2=std::max(c.topD2,d);
    std::array<std::vector<unsigned>,4> V;
    for(unsigned u=1;u<128;u++)V[(__builtin_popcount(u&U[0])&1)|((__builtin_popcount(u&U[1])&1)<<1)].push_back(u);
    for(unsigned a=1;a<4;a++)for(unsigned b=a+1;b<4;b++)
     for(unsigned x:V[a])for(unsigned y:V[b])c.maxD2[x][y]=c.maxD2[y][x]=std::max<unsigned>(c.maxD2[x][y],d);
   }
   c.faces.emplace_back(d,std::move(U));
  }
  for(unsigned p=1;p<128;p++)if(Dmax[p])c.short1[31-__builtin_clz(p)].emplace_back(p,Dmax[p]);
 }
 std::array<X,7> lower{};
 for(unsigned k=0;k<7;k++)for(unsigned i=0;i<128;i++)if(!(i>>k&1))lower[k]|=B(i);
 unsigned ng;std::cin>>ng;unsigned i,extra,w,k2;W total=0,passes=0,nn=0,ff=0,phys=0;unsigned m;W shorten=0,zero=0,full=0;
 for(unsigned t=0;t<ng;t++){
  assert(std::cin>>i>>extra>>w>>k2);
  std::array<X,3>M{};for(auto &u:M){W a,b;std::cin>>a>>b;u=X(a)|(X(b)<<64);}
  std::array<unsigned,128> raw{},weights{};for(unsigned j=0;j<128;j++){std::cin>>raw[j];weights[j]=__builtin_popcount(raw[j]);}
  std::array<std::array<unsigned char,128>,128> Wt{};
  std::array<std::array<X,128>,11> shallow{};
  for(unsigned a=1;a<128;a++)for(unsigned b=a+1;b<128;b++){
   const unsigned r=__builtin_popcount(raw[a]|raw[b]);Wt[a][b]=Wt[b][a]=r;
   for(unsigned d=r;d<=10;d++){shallow[d][a]|=B(b);shallow[d][b]|=B(a);}
  }
  unsigned nc;std::cin>>nc;std::vector<bool> live(C.size());
  for(unsigned j=0;j<nc;j++){unsigned c;std::cin>>c;assert(c<C.size());live[c]=true;}
  unsigned nf;std::cin>>nf;std::vector<std::pair<unsigned,std::vector<unsigned>>> H;
  while(nf--){
   unsigned d,r;std::cin>>d>>r;std::vector<unsigned> U(r);for(unsigned &u:U)std::cin>>u;
   H.emplace_back(d,std::move(U));
  }
  std::array<std::array<X,128>,14> T{};
  for(unsigned d=1;d<=10;d++)for(unsigned p=1;p<128;p++)if(weights[p]>d)T[d+3][0]|=B(p);
  for(unsigned j=0;j<14;j++){
   if(j<3)T[j][0]=M[j];for(unsigned z=1;z<128;z++){const unsigned k=__builtin_ctz(z);const X u=T[j][z&(z-1)];T[j][z]=((u&lower[k])<<(1u<<k))|((u&~lower[k])>>(1u<<k));}
  }
  W mask=0,unknown=0;W visit=0;
  for(const auto &c:C){
   if(!live[c.id]||c.faces.empty())continue;
   if(k2<10-c.m||c.w2>cnt(M[0])||c.w3>cnt(M[1])||c.w4>cnt(M[2]))continue;
   ++total;
   std::array<unsigned,128>F{},Inverse{};W limit=0;bool bounded=false;
   auto rec=[&](auto &self,unsigned d,X span)->bool{
    ++visit;if(++limit>budget){bounded=true;return true;}
    if(d==7){
     ++full;std::array<unsigned,128>I{};for(unsigned x=0;x<128;x++)I[F[x]]=x;
     for(unsigned y:c.dual){
      bool ok=false;for(unsigned j=0;j<5;j++)ok|=bool(__builtin_popcount(y&I[1<<j])&1);
      if(!ok){++zero;return false;}
     }
     auto proj=[](const std::vector<unsigned>&D,unsigned x){
      unsigned g=0;for(unsigned j=0;j<D.size();j++)g|=(__builtin_popcount(D[j]&x)&1)<<j;return g;
     };
     for(const auto &[z,D]:c.faces){
      std::array<unsigned,5>E{};for(unsigned j=0;j<5;j++)E[j]=proj(D,I[1<<j]);
      for(const auto &[d,V]:H)if(d<=z){
       Lin L;for(unsigned u:V)L.add(proj(D,I[u]));
       bool yes=true;for(unsigned e:E)if(L.get(e).first){yes=false;break;}
       if(yes){++shorten;return false;}
      }
     }
     return true;
    }
    const unsigned e=1u<<d;X can=~span;
    for(const auto &[z,m]:c.cons[d]){can&=T[m][F[z^e]];if(!can)return false;}
    for(const auto &[z,m]:c.short1[d]){can&=T[m+3][F[z^e]];if(!can)return false;}
    for(X k=can;k;k&=k-1){
     const unsigned z=ctz(k);X n=span;
     for(unsigned j=0;j<e;j++){F[j^e]=F[j]^z;Inverse[F[j^e]]=j^e;n|=B(F[j^e]);}
     bool canon=true;for(auto [u,v]:c.sym[d])if(F[u]>=F[v]){canon=false;break;}
     if(!canon)continue;
     if(c.topD2){
      bool viable=true;
      for(unsigned j=0;j<e&&viable;j++){
       const unsigned u=F[j^e];
       for(X w=shallow[c.topD2][u]&n;w;w&=w-1){
        const unsigned v=ctz(w);
        if(c.maxD2[j^e][Inverse[v]]>=Wt[u][v]){viable=false;break;}
       }
      }
      if(!viable){++shorten;continue;}
     }
     if(self(self,d+1,n))return true;
    }
    return false;
   };
   if(rec(rec,0,1)){mask|=W(1)<<c.id;if(bounded)unknown|=W(1)<<c.id;else{++passes;phys+=w;}}
  }
  std::cout<<i<<' '<<extra<<' '<<w<<' '<<mask<<' '<<unknown<<' '<<visit<<'\n'<<std::flush;nn+=visit;ff+=!!mask;
 }
 std::cerr<<"tested code rows "<<total<<" passing "<<passes<<" weighted "<<phys<<" passing geometries/augmentations "<<ff<<" exact search nodes "<<nn<<" fully tested "<<full<<" zero outputs "<<zero<<" shortening cuts "<<shorten<<'\n';
}
