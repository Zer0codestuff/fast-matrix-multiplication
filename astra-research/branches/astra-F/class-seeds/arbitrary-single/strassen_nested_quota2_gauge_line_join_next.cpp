// Join the rank-two exterior pairs across all relaxed-nonzero quotient lines.
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <set>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;using Q=std::array<W,3>;using Leaf=std::array<U,7>;
struct Hash {size_t operator()(Q x)const{W a=x[0]^(x[1]*0xa0761d6478bd642fULL)^(x[2]*0xe7037ed1a0b428dbULL);a^=a>>29;return (a*0x2127599bf4325c37ULL)^(a>>47);}};
struct Pair {unsigned a,b,c,d;Leaf rep,dif;std::array<W,7>g;};
struct Bucket{Q key;std::vector<Pair>P;};
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> word{};
std::array<std::array<U,65536>,36> residue{};
std::array<std::array<unsigned char,16>,16>D{};
using InnerMap=std::array<std::array<unsigned,4>,2>;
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
W linekey(unsigned a,unsigned b,unsigned c){std::array<unsigned,3>t{a,b,c};std::sort(t.begin(),t.end());return (W(t[0])<<32)|(W(t[1])<<16)|t[2];}
std::array<unsigned,3> decode(W x){return {unsigned(x>>32),unsigned((x>>16)&65535),unsigned(x&65535)};}
unsigned max_rows(const std::array<std::vector<unsigned>,7>&o){
 // This is a conservative upper bound: gauges may be chosen independently even before other factors are constrained.
 unsigned u=0;for(auto&V:o)for(unsigned x:V)u|=x;return __builtin_popcount(u);
}
Leaf blocks(unsigned a,unsigned b){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(a>>(4*i))&15][(b>>(4*j))&15];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc<2)return 1;
 std::array<U,16>P{};std::array<unsigned,16>idx{};
 for(unsigned i=0;i<7;i++){
   unsigned a,b;if(!(std::cin>>a>>b))return 2;U x=mat(a,b);unsigned y=1<<i;
   while(x){unsigned h=31-__builtin_clz(x);if(!P[h]){P[h]=x;idx[h]=y;break;}x^=P[h];y^=idx[h];}
   if(!x)return 3;
 }
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  U x=mat(a,b);unsigned y=0;
  for(int j=15;j>=0;j--)if((x>>j&1)&&P[j]){x^=P[j];y^=idx[j];}
  D[a][b]=y;
 }
 unsigned n;std::cin>>n;if(n!=36)return 4;
 for(unsigned u=0;u<n;u++){
  std::array<U,7>X;for(U&t:X)std::cin>>t;
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=X[j];if(members[x]>>u&1)return 5;members[x]|=W(1)<<u;word[u][x]=q;}
  U P0[16]={};for(U z:X){while(z){unsigned i=31-__builtin_clz(z);if(!P0[i]){P0[i]=z;break;}z^=P0[i];}if(!z)return 11;}
  for(unsigned a=0;a<65536;a++){
   U z=a;for(int j=15;j>=0;j--)if((z>>j&1)&&P0[j])z^=P0[j];unsigned q=0,k=0;for(unsigned j=0;j<16;j++)if(!P0[j])q|=((z>>j&1)<<k++);if(k!=9)return 12;residue[u][a]=q;
  }
 }
 std::vector<InnerMap> moves;for(InnerMap U;std::cin>>U[0][0];){for(unsigned j=1;j<4;j++)std::cin>>U[0][j];for(unsigned j=0;j<4;j++)std::cin>>U[1][j];moves.push_back(U);}if(moves.size()!=6)return 8;
 const bool zero=argc>2;std::ifstream I(argv[1]);
 std::unordered_map<Q,unsigned,Hash>M;std::vector<Bucket>L;std::vector<Pair>Z;unsigned a,b,c,d;Q q;
 while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){
  if(q==Q{}&&!zero)continue;const Leaf X=blocks(a,b),Y=blocks(c,d);
  Pair P{a,b,c,d,X,{},{}};
  for(unsigned j=0;j<7;j++){P.dif[j]=X[j]^Y[j];P.g[j]=members[P.dif[j]];if(!P.g[j])return 6;}
  if(q==Q{})Z.push_back(P);else {auto [i,yes]=M.try_emplace(q,L.size());if(yes)L.push_back(Bucket{q,{}});L[i->second].P.push_back(P);}
 }
 std::vector<std::vector<unsigned>> action;
 for(auto &g:moves){
  std::vector<unsigned> X;std::vector<bool>seen(L.size());
  for(const auto&A:L){auto t=M.find(move_class(A.key,g));if(t==M.end()||seen[t->second]||A.P.size()!=L[t->second].P.size())return 9;X.push_back(t->second);seen[t->second]=true;}
  action.push_back(std::move(X));
 }
 W lines=0,pairs=0,two=0,all3=0,valid=0,rows=0,N[16]{};unsigned maximum=0;
 std::array<W,32>next_cap{};
 auto triple=[&](const Pair&a,const Pair&b,const Pair&c,const std::array<W,7>&A){
  ++pairs;std::array<W,7>G;
  for(unsigned i=0;i<7;i++){G[i]=A[i]&c.g[i];if(!G[i])return;}
  ++all3;Leaf M0;for(unsigned i=0;i<7;i++){M0[i]=a.rep[i]^b.rep[i]^c.rep[i];G[i]&=members[M0[i]];if(!G[i])return;}
  ++valid;
  unsigned masks=0;std::array<unsigned,16> all{};
  for(unsigned i=0;i<7;i++){
   std::array<unsigned,16> L{};
   for(W v=G[i];v;v&=v-1){
    unsigned g=__builtin_ctzll(v);const auto&W0=word[g];unsigned A=W0[a.dif[i]],B=W0[b.dif[i]],C=W0[c.dif[i]],D=W0[M0[i]];
    unsigned w=A|B|C|D;std::array<unsigned,16>K{};while(w){unsigned h=__builtin_ctz(w);w&=w-1;
     unsigned r=((A>>h)&1)|(((B>>h)&1)<<1)|(((C>>h)&1)<<2)|(((D>>h)&1)<<3);masks|=1<<r;++K[r];
    }
    for(unsigned j=1;j<16;j++)L[j]=std::max(L[j],K[j]);
   }
   for(unsigned j=1;j<16;j++)all[j]+=L[j];
  }
  unsigned nc=1;for(unsigned x:all)nc+=std::min(2u,x);++next_cap[nc];
  if(nc>=8&&std::getenv("SAVE_NEXT")){
    std::cout<<"next ";for(const auto&t:std::array<const Pair*,3>{&a,&b,&c})std::cout<<t->a<<' '<<t->b<<' '<<t->c<<' '<<t->d<<' ';for(auto v:G)std::cout<<v<<' ';std::cout<<nc<<'\n';
  }
  unsigned nr=__builtin_popcount(masks);++N[nr];if(nr<7)return;++rows;
  if(rows<=2000){for(const auto&t:std::array<const Pair*,3>{&a,&b,&c})std::cout<<t->a<<' '<<t->b<<' '<<t->c<<' '<<t->d<<' ';for(auto v:G)std::cout<<v<<' ';std::cout<<nr<<'\n';}
 };
 if(!zero){
 std::set<W>seen;W all_lines=0;
 for(unsigned i=0;i<L.size();i++)for(unsigned j=i+1;j<L.size();j++){
  Q q={L[i].key[0]^L[j].key[0],L[i].key[1]^L[j].key[1],L[i].key[2]^L[j].key[2]};auto k=M.find(q);
  if(k==M.end()||k->second<=j)continue;const W key=linekey(i,j,k->second);
  if(!seen.insert(key).second)continue;
  std::vector<W>queue{key};for(unsigned h=0;h<queue.size();h++){
   const auto abc=decode(queue[h]);for(const auto&g:action){W w=linekey(g[abc[0]],g[abc[1]],g[abc[2]]);if(seen.insert(w).second)queue.push_back(w);}
  }
  if(216%queue.size())return 10;all_lines+=queue.size();++lines;
  if(lines%100==0)std::cerr<<"progress "<<all_lines<<' '<<lines<<' '<<pairs<<' '<<all3<<' '<<valid<<' '<<rows<<'\n';
  for(const auto&A:L[i].P)for(const auto&B:L[j].P){
   std::array<W,7>G;bool ok=true;for(unsigned h=0;h<7;h++){G[h]=A.g[h]&B.g[h];if(!G[h]){ok=false;break;}}
   if(!ok)continue;++two;
   for(const auto&C:L[k->second].P)triple(A,B,C,G);
  }
 }
 std::cerr<<"lines before orbit "<<all_lines<<'\n';
  std::cerr<<"next capacity";for(unsigned j=0;j<next_cap.size();j++)if(next_cap[j])std::cerr<<' '<<j<<':'<<next_cap[j];std::cerr<<'\n';
 }else{
   std::vector<std::vector<unsigned>> index(7*36*512);W zero_pairs=0,zero_sites=0,cross_pairs=0,matches=0,rows0=0;
   auto route=[](unsigned e,unsigned g,unsigned q){return (e*36+g)*512+q;};
   for(unsigned p=0;p<Z.size();p++){
     const auto&A=Z[p];int e=-1;unsigned cnt=0;
     for(unsigned j=0;j<7;j++)if(A.rep[j]){e=j;cnt++;}
     if(cnt!=1)return 13;
     bool ok=true;for(unsigned j=0;j<7;j++)if(j!=unsigned(e)&&A.dif[j])ok=false;
     if(!ok)continue;
     const U other=A.rep[e]^A.dif[e];if(!other)return 14;
     W valid=A.g[e] & ~members[A.rep[e]] & ~members[other];if(!valid)continue;
     ++zero_pairs;
     for(W x=valid;x;x&=x-1){unsigned g=__builtin_ctzll(x);unsigned q=residue[g][A.rep[e]];if(!q)return 15;
         index[route(e,g,q)].push_back(p);++zero_sites;
     }
   }
   std::cerr<<"zero pair index "<<Z.size()<<' '<<zero_pairs<<' '<<zero_sites<<'\n';
   std::vector<bool>seen(L.size());W total=0;
   for(unsigned i=0;i<L.size();i++){
    if(seen[i])continue;std::vector<unsigned>Q{i};seen[i]=true;
    for(unsigned j=0;j<Q.size();j++)for(auto &g:action){const unsigned t=g[Q[j]];if(!seen[t]){seen[t]=true;Q.push_back(t);}}
    if(216%Q.size())return 16;total+=Q.size();++lines;
    if(lines%50==0)std::cerr<<"progress zero "<<total<<' '<<lines<<' '<<cross_pairs<<' '<<matches<<' '<<rows0<<'\n';
    const auto &F=L[i].P;
    for(unsigned j=0;j<F.size();j++)for(unsigned k=0;k<j;k++){
      const Pair &B=F[j],&C=F[k];
      std::array<W,7>G,H;Leaf T{};unsigned err=0;bool ok=true;
      for(unsigned e=0;e<7;e++){
        G[e]=B.g[e]&C.g[e];if(!G[e]){ok=false;break;}
        T[e]=B.rep[e]^C.rep[e];H[e]=G[e]&members[T[e]];if(!H[e])err|=1<<e;
        if(__builtin_popcount(err)>1){ok=false;break;}
      }
      if(!ok)continue;++cross_pairs;
      for(unsigned e=0;e<7;e++){
       if(err&&err!=(1u<<e))continue;
       const W J=G[e]&~members[T[e]];if(!J)continue;
       unsigned base=0;std::array<unsigned,16> all{};
       for(unsigned j=0;j<7;j++)if(j!=e){
        std::array<unsigned,16>L0{};
        for(W v=H[j];v;v&=v-1){
         const unsigned g=__builtin_ctzll(v);const auto&W0=word[g];unsigned b=W0[B.dif[j]],c=W0[C.dif[j]],d=W0[T[j]];
         unsigned w=b|c|d;std::array<unsigned,16> K0{};while(w){unsigned h=__builtin_ctz(w);w&=w-1;unsigned r=(((b>>h)&1)<<1)|(((c>>h)&1)<<2)|(((d>>h)&1)<<3);base|=1<<r;++K0[r];}
         for(unsigned h=1;h<16;h++)L0[h]=std::max(L0[h],K0[h]);
        }
        for(unsigned h=1;h<16;h++)all[h]+=L0[h];
       }
       for(W v=J;v;v&=v-1){
        const unsigned g=__builtin_ctzll(v);const unsigned r=residue[g][T[e]];if(!r)return 17;
        for(unsigned j:index[route(e,g,r)]){
         ++matches;const Pair &A=Z[j];const auto&W0=word[g];const U M=A.rep[e]^T[e];
         if(!(members[M]>>g&1))return 18;
         unsigned aa=W0[A.dif[e]],b=W0[B.dif[e]],c=W0[C.dif[e]],d=W0[M];
         auto Counts=all;unsigned s=base,w=aa|b|c|d;while(w){unsigned h=__builtin_ctz(w);w&=w-1;unsigned t=((aa>>h)&1)|(((b>>h)&1)<<1)|(((c>>h)&1)<<2)|(((d>>h)&1)<<3);s|=1<<t;++Counts[t];}
         unsigned nc=1;for(unsigned x:Counts)nc+=std::min(2u,x);++next_cap[nc];
         if(nc>=8&&std::getenv("SAVE_NEXT")){
           std::cout<<"next ";for(const auto&t:std::array<const Pair*,3>{&A,&B,&C})std::cout<<t->a<<' '<<t->b<<' '<<t->c<<' '<<t->d<<' ';for(unsigned k=0;k<7;k++)std::cout<<(k==e?(W(1)<<g):H[k])<<' ';std::cout<<nc<<'\n';
         }
         const unsigned count=__builtin_popcount(s);++N[count];if(count<7)continue;++rows0;
         if(rows0<=2000){for(const auto&t:std::array<const Pair*,3>{&A,&B,&C})std::cout<<t->a<<' '<<t->b<<' '<<t->c<<' '<<t->d<<' ';std::cout<<e<<' '<<g<<' '<<count<<'\n';}
        }
       }
      }
    }
   }
   if(total!=L.size())return 19;
   std::cerr<<"next capacity";for(unsigned j=0;j<next_cap.size();j++)if(next_cap[j])std::cerr<<' '<<j<<':'<<next_cap[j];std::cerr<<'\n';
   std::cerr<<"end zero "<<total<<' '<<lines<<' '<<cross_pairs<<' '<<matches<<' '<<rows0<<" row histogram";for(unsigned i=0;i<16;i++)if(N[i])std::cerr<<' '<<i<<':'<<N[i];std::cerr<<'\n';
   return 0;
 }
 std::cerr<<"end "<<lines<<' '<<two<<' '<<pairs<<' '<<all3<<' '<<valid<<' '<<rows<<" row histogram";for(unsigned i=0;i<16;i++)if(N[i])std::cerr<<' '<<i<<':'<<N[i];std::cerr<<'\n';
}
