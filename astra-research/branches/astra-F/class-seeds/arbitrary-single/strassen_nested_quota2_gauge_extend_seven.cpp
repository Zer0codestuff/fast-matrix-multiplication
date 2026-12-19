// Extend F77 balanced nonzero-relaxed frames by one point (3,2,2), all pair anchors rank two.
#include <array>
#include <cassert>

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;using X=uint32_t;using Leaf=std::array<U,7>;
struct Pt{unsigned a,b;};
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> word{};
std::array<std::array<unsigned char,16>,16>D{};
Leaf block(Pt p){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(p.a>>(4*i))&15][(p.b>>(4*j))&15];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
int relaxed_leaf(Pt p,const std::array<Pt,7>&F){
 auto outer=[](unsigned w){unsigned a=0;for(unsigned i=0;i<4;i++){unsigned b=w>>(4*i)&15;if(!b)continue;if(a&&a!=b)return 0u;a=b;}return a;};
 unsigned a=outer(p.a),b=outer(p.b);
 for(unsigned i=0;i<7;i++)if(F[i].a==a&&F[i].b==b)return i;
 return -1;
}
X ident(Pt r){return (X(r.a)<<16)|r.b;}
Pt point(X x){return {x>>16,x&65535};}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3)return 1;
 std::array<U,16>P{};std::array<unsigned,16>idx{};std::array<Pt,7>F;
 for(unsigned i=0;i<7;i++){
   unsigned a,b;if(!(std::cin>>a>>b))return 2;F[i]={a,b};U x=mat(a,b);unsigned y=1<<i;
   while(x){unsigned h=31-__builtin_clz(x);if(!P[h]){P[h]=x;idx[h]=y;break;}x^=P[h];y^=idx[h];}
   if(!x)return 3;
 }
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  U x=mat(a,b);unsigned y=0;
  for(int j=15;j>=0;j--)if((x>>j&1)&&P[j]){x^=P[j];y^=idx[j];}D[a][b]=y;
 }
 std::unordered_map<unsigned,std::set<unsigned>>r,s;
 auto kron=[](unsigned a,unsigned b){unsigned x=0;for(unsigned j=0;j<4;j++)if(b>>j&1)x|=a<<(4*j);return x;};
 unsigned n;std::cin>>n;if(n!=36)return 4;
 for(unsigned u=0;u<n;u++){
  std::array<U,7>X;for(U&t:X)std::cin>>t;
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=X[j];if(members[x]>>u&1)return 5;members[x]|=W(1)<<u;word[u][x]=q;}
  for(U x:X){
   unsigned a=0,b=0;for(unsigned j=0;j<4;j++){unsigned q=x>>(4*j)&15;if(q){if(b&&b!=q)return 6;b=q;a|=1<<j;}}
   for(auto [u0,v0]:F){unsigned z=kron(u0,a),w=kron(v0,b);r[z].insert(w);s[w].insert(z);}
  }
 }
 std::unordered_map<X,std::vector<X>>adj;adj.reserve(500000);
 std::ifstream I(argv[1]);unsigned a,b,c,d;std::array<W,3>q;W count=0;
 while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){
  X x=ident({a,b}),y=ident({c,d});
  adj[x].push_back(y);adj[y].push_back(x);++count;
 }
 std::cerr<<"rank2 nonzero pairs "<<count<<" pts "<<adj.size()<<'\n';
 std::ifstream Q(argv[2]);std::string type;W frames=0,nbr=0,ok=0,rich=0;std::array<W,32>H{};
 while(Q>>type){
  if(type!="next")return 7;
  std::array<Pt,6>T;for(auto&x:T)Q>>x.a>>x.b;
  std::array<W,7>G,H0;for(auto&x:G)Q>>x;
  unsigned capacity;Q>>capacity;assert(capacity>=8);
  Leaf V0[4];auto W0=block(T[0]),W1=block(T[2]),W2=block(T[4]);
  auto X0=block(T[1]),X1=block(T[3]),X2=block(T[5]);
  for(unsigned i=0;i<7;i++){
   V0[0][i]=W0[i]^X0[i];V0[1][i]=W1[i]^X1[i];V0[2][i]=W2[i]^X2[i];V0[3][i]=W0[i]^W1[i]^W2[i];
   W v=members[V0[0][i]]&members[V0[1][i]]&members[V0[2][i]]&members[V0[3][i]];
   if(!G[i]||(v&G[i])!=G[i])return 8;
  }
  ++frames;for(unsigned e=0;e<3;e++){
   const Pt p=T[2*e],p1=T[2*e+1];const auto b0=block(p);
   std::set<X>N0;auto it=adj.find(ident(p));if(it!=adj.end())N0.insert(it->second.begin(),it->second.end());
   if(r.count(p.a))for(auto x:r.at(p.a))if(p.b^x)N0.insert(ident({p.a,p.b^x}));
   if(s.count(p.b))for(auto x:s.at(p.b))if(p.a^x)N0.insert(ident({p.a^x,p.b}));
   N0.erase(ident(p));N0.erase(ident(p1));
   for(X x:N0){
     ++nbr;const auto t=point(x);Leaf U0=block(t);bool fail=false;const int e0=relaxed_leaf(t,F);
     for(unsigned i=0;i<7;i++){const auto exact=U0[i];U0[i]^=b0[i];H0[i]=members[U0[i]]&G[i];if(int(i)==e0)H0[i]&=~members[exact];if(!H0[i]){fail=true;break;}}
     if(fail)continue;++ok;W P0=0;
     for(unsigned i=0;i<7;i++)for(W v=H0[i];v;v&=v-1){
        const auto&W2=word[__builtin_ctzll(v)];
        std::array<unsigned,5>O{W2[V0[0][i]],W2[V0[1][i]],W2[V0[2][i]],W2[V0[3][i]],W2[U0[i]]};
        unsigned w=O[0]|O[1]|O[2]|O[3]|O[4];while(w){unsigned j=__builtin_ctz(w);w&=w-1;unsigned r=0;for(unsigned k=0;k<5;k++)r|=((O[k]>>j)&1)<<k;P0|=W(1)<<r;}
     }
     unsigned n=__builtin_popcountll(P0);++H[n];if(n<8)continue;++rich;
     if(rich<=100000){for(const auto&t:T)std::cout<<t.a<<' '<<t.b<<' ';std::cout<<e<<' '<<t.a<<' '<<t.b;for(auto w:H0)std::cout<<' '<<w;std::cout<<' '<<n<<'\n';}
   }
  }
 }
 std::cerr<<"end "<<frames<<' '<<nbr<<' '<<ok<<' '<<rich<<" row histogram";for(unsigned i=0;i<32;i++)if(H[i])std::cerr<<' '<<i<<':'<<H[i];std::cerr<<'\n';
}
