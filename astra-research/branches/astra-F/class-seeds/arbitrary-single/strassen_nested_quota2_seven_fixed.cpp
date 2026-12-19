// Fixed-center q2/k7 (3,2,2) enumeration restricted to buckets with a rank-two-difference anchor.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint64_t;using Q=std::array<U,4>;
struct Hash{size_t operator()(const Q&x)const{U z=0xa0761d6478bd642fULL;for(U u:x){u^=u>>26;z^=u*0x2127599bf4325c37ULL;z=(z<<21)|(z>>43);}return z;}};
struct Point{unsigned a,b;U native;};
struct Pair {Point a,b;U d;unsigned rank1;};
struct Three {Point a,b,c;U d0,d1;};
struct Bucket{Q key;std::vector<Pair>P;std::vector<Three>T;};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);unsigned n;if(!(std::cin>>n))return 1;
 std::vector<Bucket>G;std::unordered_map<Q,unsigned,Hash> map;map.reserve(2*n);
 for(unsigned i=0;i<n;i++){
  Q x;for(U&z:x)std::cin>>z;unsigned p;std::cin>>p;std::vector<Point>V(p);for(auto&t:V)std::cin>>t.a>>t.b>>t.native;
  Bucket S{x,{},{}};
  for(unsigned j=0;j<p;j++)for(unsigned k=0;k<j;k++)S.P.push_back({V[k],V[j],V[k].native^V[j].native,unsigned((V[k].a==V[j].a)||(V[k].b==V[j].b))});
  for(unsigned j=0;j<p;j++)for(unsigned k=0;k<j;k++)for(unsigned r=0;r<k;r++)S.T.push_back({V[r],V[k],V[j],V[r].native^V[k].native,V[r].native^V[j].native});
  if(S.P.empty())continue;
  map.emplace(x,G.size());G.push_back(std::move(S));
 }
 std::cerr<<"active buckets "<<G.size()<<'\n';
 U lines=0,pairs=0,support=0,rows=0,low=0;
 auto attend=[&](const Bucket&X,const Bucket&Y,const Bucket&Z){
  for(const Three&a:X.T)for(const Pair&b:Y.P)for(const Pair&c:Z.P){
   if(b.rank1+c.rank1>=2)continue;
   ++pairs;
   std::array<U,5>V{a.d0,a.d1,b.d,c.d,a.a.native^b.a.native^c.a.native};
   U all=0;for(U x:V)all|=x;if(__builtin_popcountll(all)<8)continue;++support;
   U gram=0,z=all;while(z){unsigned r=__builtin_ctzll(z);z&=z-1;unsigned t=0;for(unsigned j=0;j<5;j++)t|=((V[j]>>r)&1)<<j;gram|=U(1)<<t;}
   if(__builtin_popcountll(gram)<8)continue;++rows;
   bool ok=true;std::array<U,32>S{};
   for(unsigned q=1;q<32;q++){unsigned j=__builtin_ctz(q);S[q]=S[q^(1<<j)]^V[j];if(!S[q]){ok=false;break;}}
   if(!ok)continue;
   for(unsigned x=1;x<32&&ok;x++)for(unsigned y=x+1;y<32&&ok;y++){
    const U d=S[x]|S[y];if(__builtin_popcountll(d)<3){ok=false;break;}
    for(unsigned z=y+1;z<32;z++)if(z!=(x^y)&&__builtin_popcountll(d|S[z])<5){ok=false;break;}
   }
   if(!ok)continue;++low;
   for(const auto&t:std::array<Point,7>{a.a,a.b,a.c,b.a,b.b,c.a,c.b})std::cout<<t.a<<' '<<t.b<<' '<<t.native<<' ';std::cout<<'\n';
  }
 };
 for(unsigned i=0;i<G.size();i++)for(unsigned j=i+1;j<G.size();j++){
  Q q;for(unsigned r=0;r<4;r++)q[r]=G[i].key[r]^G[j].key[r];auto h=map.find(q);if(h==map.end()||h->second<=j)continue;
  ++lines;auto&L=G[h->second];attend(G[i],G[j],L);attend(G[j],G[i],L);attend(L,G[i],G[j]);
 }
 std::cerr<<"counts "<<lines<<' '<<pairs<<' '<<support<<' '<<rows<<' '<<low<<'\n';
}
