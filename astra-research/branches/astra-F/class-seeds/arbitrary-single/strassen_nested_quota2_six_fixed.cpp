// Exact quotient-line join for a fixed nested binary center, using mandatory rank-two pairs.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint64_t;using Q=std::array<U,4>;
struct Hash{size_t operator()(const Q&x)const{U z=0xa0761d6478bd642fULL;for(U u:x){u^=u>>26;z^=u*0x2127599bf4325c37ULL;z=(z<<21)|(z>>43);}return z;}};
struct Point{unsigned a,b;U native;};
struct Pair{Point p,q;U diff;};
struct Bucket{Q key;std::vector<Pair>P;};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n;if(!(std::cin>>n))return 1;
 std::vector<Bucket>G;std::unordered_map<Q,unsigned,Hash> map;map.reserve(2*n);
 for(unsigned i=0;i<n;i++){
  Q x;for(U&z:x)std::cin>>z;unsigned p;std::cin>>p;std::vector<Point>V(p);for(auto&t:V)std::cin>>t.a>>t.b>>t.native;
  std::vector<Pair>S;
  for(unsigned j=0;j<p;j++)for(unsigned k=0;k<j;k++)if(V[j].a!=V[k].a&&V[j].b!=V[k].b){const U d=V[j].native^V[k].native;if(__builtin_popcountll(d)>1)S.push_back({V[k],V[j],d});}
  if(S.empty())continue;
  map.emplace(x,G.size());G.push_back({x,std::move(S)});
 }
 std::cerr<<"active buckets "<<G.size()<<'\n';
 U lines=0,pairs=0,support=0,rows=0,low=0;
 for(unsigned i=0;i<G.size();i++)for(unsigned j=i+1;j<G.size();j++){
  Q q;for(unsigned r=0;r<4;r++)q[r]=G[i].key[r]^G[j].key[r];auto h=map.find(q);if(h==map.end()||h->second<=j)continue;
  ++lines;auto&L=G[h->second];
  for(const Pair& a:G[i].P)for(const Pair& b:G[j].P)for(const Pair& c:L.P){
   ++pairs;
   const std::array<U,4> V{a.diff,b.diff,c.diff,a.p.native^b.p.native^c.p.native};
   U all=0;for(U x:V)all|=x;if(__builtin_popcountll(all)<7)continue;++support;
   U gram=0,z=all;while(z){unsigned r=__builtin_ctzll(z);z&=z-1;unsigned t=0;for(unsigned j=0;j<4;j++)t|=((V[j]>>r)&1)<<j;gram|=U(1)<<t;}
   if(__builtin_popcountll(gram)<7)continue;++rows;
   bool ok=true;std::array<U,16>S{};
   for(unsigned q=1;q<16;q++){unsigned j=__builtin_ctz(q);S[q]=S[q^(1<<j)]^V[j];if(__builtin_popcountll(S[q])<2){ok=false;break;}}
   if(!ok)continue;
   // Support of every degree-two or degree-three subspace of relations.
   for(unsigned x=1;x<16&&ok;x++)for(unsigned y=x+1;y<16&&ok;y++){
    const U d=S[x]|S[y];if(__builtin_popcountll(d)<4){ok=false;break;}
    for(unsigned z=y+1;z<16;z++)if(z!=(x^y)&&__builtin_popcountll(d|S[z])<6){ok=false;break;}
   }
   if(!ok)continue;++low;
   for(const auto&t:std::array<Point,6>{a.p,a.q,b.p,b.q,c.p,c.q})std::cout<<t.a<<' '<<t.b<<' '<<t.native<<' ';std::cout<<'\n';
  }
 }
 std::cerr<<"counts "<<lines<<' '<<pairs<<' '<<support<<' '<<rows<<' '<<low<<'\n';
}
