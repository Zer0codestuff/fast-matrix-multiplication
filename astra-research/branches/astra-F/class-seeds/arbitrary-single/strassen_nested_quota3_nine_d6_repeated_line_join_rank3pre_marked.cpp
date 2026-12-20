#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using W=uint64_t;
using U=uint16_t;
using Pt=uint32_t;
using Mask=std::array<W,7>;
using Leaf=std::array<U,7>;
using Label=std::array<W,3>;
struct Row{unsigned a,b,c;};
struct Lin{
 std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
struct Hlabel{size_t operator()(const Label& a) const{W h=0x9E3779B97F4A7C15ULL;for(W v:a)h=(h^(v+0xe7037ed1a0b428dbULL))*0xa0761d6478bd642fULL;return h^(h>>23);}};
bool good(const Mask&A){return std::all_of(A.begin(),A.end(),[](W w){return w!=0;});}
Mask join(Mask A,const Mask&B){for(unsigned e=0;e<7;e++)A[e]&=B[e];return A;}
U dy(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
struct It{Label q{};Leaf X{};};
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=4)return 1;
 std::ifstream kin(argv[3]);unsigned nk;kin>>nk;assert(nk==6);
 std::vector<std::array<std::array<U,65536>,2>> km(nk);
 auto act=[](unsigned x,const std::array<unsigned,4>&F){unsigned z=0;for(;x;x&=x-1)z^=F[__builtin_ctz(x)];return z;};
 for(auto &K:km)for(auto &u:K){std::array<unsigned,4> F;for(auto &x:F)kin>>x;for(unsigned p=0;p<65536;p++)for(unsigned j=0;j<4;j++)for(unsigned k=0;k<4;k++)if(F[j]>>k&1)u[p]^=(p>>(4*j)&15)<<(4*k);}
 auto mark=[&](Pt p,Pt q){
  const auto base=std::minmax(p,q);
  for(const auto &K:km){
   auto move=[&](Pt a){return (Pt(K[0][a>>16])<<16)|K[1][a&65535];};
   const auto a=move(p),b=move(q);if(std::pair{std::min(a,b),std::max(a,b)}<std::pair{base.first,base.second})return false;
  }return true;
 };
 unsigned cap=0;
 std::map<std::array<unsigned,7>,W> Rc;
 std::ifstream RIn(argv[2]);while(RIn){std::array<unsigned,7> f;W m;if(!(RIn>>f[0]))break;for(unsigned e=1;e<7;e++)RIn>>f[e];RIn>>m;assert(RIn&&Rc.emplace(f,m).second);}
 std::array<Row,7> O;Lin L;
 for(unsigned e=0;e<7;e++){auto &u=O[e];std::cin>>u.a>>u.b>>u.c;assert(L.add(dy(u.a,u.b),1<<e));}
 std::array<unsigned,9> cols;for(unsigned j=0,i=0;j<16;j++)if(!L.A[j])cols[i++]=j;
 unsigned miss[16][16]{},native[16][16]{};U preL[16][512]{},preR[16][512]{};
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  auto [z,q]=L.get(dy(a,b));native[a][b]=q;
  for(unsigned j=0;j<9;j++)miss[a][b]|=(z>>cols[j]&1)<<j;
  preL[b][miss[a][b]]|=1u<<a;preR[a][miss[a][b]]|=1u<<b;
 }
 unsigned n;std::cin>>n;assert(n==36);
 std::array<std::array<Row,7>,36> G;
 static std::array<W,65536> mem{};
 static std::array<std::array<uint8_t,65536>,36> co{};
 for(unsigned g=0;g<36;g++){
  for(auto &t:G[g])std::cin>>t.a>>t.b>>t.c;
  for(unsigned m=0;m<128;m++){
   U y=0;for(unsigned j=0;j<7;j++)if(m>>j&1)y^=dy(G[g][j].a,G[g][j].b);
   assert(!(mem[y]>>g&1));mem[y]|=W(1)<<g;co[g][y]=m;
  }
 }
 auto get9=[](const Label&z,unsigned i){const unsigned a=9*i;W v=z[a>>6]>>(a&63);if((a&63)>55)v|=z[(a>>6)+1]<<(64-(a&63));return unsigned(v&511);};
 auto set9=[](Label&z,unsigned i,W v){const unsigned a=9*i;z[a>>6]|=v<<(a&63);if((a&63)>55)z[(a>>6)+1]|=v>>(64-(a&63));};
 std::unordered_map<Pt,It> IC;
 auto it=[&](Pt p)->const It&{
  auto f=IC.find(p);if(f!=IC.end())return f->second;
  It z;
  for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
   const unsigned a=p>>(16+4*i)&15,b=p>>(4*j)&15;
   set9(z.q,4*i+j,miss[a][b]);
   for(unsigned u=native[a][b];u;u&=u-1)z.X[__builtin_ctz(u)]|=1<<(4*i+j);
  }
  return IC.emplace(p,z).first->second;
 };
 std::unordered_map<Pt,std::pair<unsigned,U>> W0;
 std::vector<Pt> zero;
 auto pack=[](unsigned a,unsigned b){unsigned x=0;for(unsigned i=0;i<4;i++)if(b>>i&1)x|=a<<(4*i);return x;};
 for(unsigned e=0;e<7;e++)for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++){
  Pt p=(pack(O[e].a,a)<<16)|pack(O[e].b,b);
  assert(W0.emplace(p,std::make_pair(e,dy(a,b))).second);zero.push_back(p);
 }
 assert(zero.size()==1575);
 std::unordered_map<Label,std::vector<Pt>,Hlabel> Fc;
 auto fiber=[&](const Label& q)->const std::vector<Pt>&{
  if(q==Label{})return zero;
  if(auto u=Fc.find(q);u!=Fc.end())return u->second;
  unsigned m0=0;while(!get9(q,m0))m0++;
  unsigned A[4][4];for(unsigned i=0;i<16;i++)A[i/4][i%4]=get9(q,i);
  const unsigned i0=m0/4,j0=m0%4;
  std::vector<Pt> ans;
  for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++)if(miss[a][b]==A[i0][j0]){
   std::array<U,4> U0{},V0{};
   for(unsigned i=0;i<4;i++)U0[i]=i==i0?(1<<a):preL[b][A[i][j0]];
   for(unsigned j=0;j<4;j++)V0[j]=j==j0?(1<<b):preR[a][A[i0][j]];
   auto go=[&](auto &self,unsigned i,unsigned A0,std::array<U,4> V)->void{
    if(i==4){
     auto r=[&](auto &r0,unsigned j,unsigned B)->void{
      if(j==4){Pt p=(A0<<16)|B;assert(it(p).q==q);ans.push_back(p);return;}
      for(unsigned v=V[j];v;v&=v-1)r0(r0,j+1,B|(__builtin_ctz(v)<<(4*j)));
     };r(r,0,0);return;
    }
    for(unsigned u=U0[i];u;u&=u-1){
     unsigned x=__builtin_ctz(u);auto W=V;
     for(unsigned j=0;j<4;j++)W[j]&=preR[x][A[i][j]];
     if(W[0]&&W[1]&&W[2]&&W[3])self(self,i+1,A0|(x<<(4*i)),W);
    }
   };go(go,0,0,V0);
  }
  std::sort(ans.begin(),ans.end());assert(std::adjacent_find(ans.begin(),ans.end())==ans.end());
  return Fc.emplace(q,std::move(ans)).first->second;
 };
 struct Pair{Pt p,q;unsigned raw,res;Mask G;bool mark;};
 struct Case{std::array<unsigned,7> F;unsigned w;std::vector<Pair>P;};
 std::vector<Case> T;
 std::ifstream in(argv[1]);std::string h;
 while(in>>h){
  if(h=="profile"){Case c;unsigned n;for(unsigned &x:c.F)in>>x;in>>c.w>>n;c.P.reserve(n);T.push_back(std::move(c));}
  else if(h=="pair"){Pair u;unsigned a,b,c,d;in>>a>>b>>c>>d>>u.raw>>u.res;u.p=(a<<16)|b;u.q=(c<<16)|d;for(W &m:u.G)in>>m;assert(it(u.p).q==it(u.q).q);u.mark=mark(u.p,u.q);T.back().P.push_back(u);}
  else return 2;
 }
 for(const auto&A:T){
  W R=Rc.at(A.F);std::array<std::array<W,64>,64> plane{};
  for(unsigned a=1;a<64;a++)for(unsigned b=a+1;b<64;b++){
   W allowed=0;
   for(W w=R;w;w&=w-1){
    const unsigned c=__builtin_ctzll(w);
    if(!c||c==a||c==b||c==(a^b))continue;
    if((R>>(c^a)&1)&&(R>>(c^b)&1)&&(R>>(c^a^b)&1))allowed|=W(1)<<c;
   }
   plane[a][b]=plane[b][a]=allowed;
  }
  Lin H;
  auto embed=[&](unsigned e,unsigned v){return unsigned(dy(O[e].c,v));};
  std::array<std::vector<unsigned>,7> ids;
  std::array<std::array<std::vector<unsigned>,36>,7> ind;
  for(unsigned e=0;e<7;e++)for(unsigned f=A.F[e];f;f&=f-1){const auto j=__builtin_ctz(f);ids[e].push_back(j);H.add(embed(e,j),1<<H.r);}
  assert(H.r==6);
  std::array<unsigned,7> off{};
  std::vector<unsigned> positions;
  for(unsigned e=0;e<7;e++){
   off[e]=positions.size();for(unsigned p:ids[e])positions.push_back(H.get(embed(e,p)).second);
   for(unsigned g=0;g<36;g++){
    for(unsigned p:ids[e]){
     unsigned k=0;while(k<7&&G[g][k].c!=p)k++;
     if(k==7){ind[e][g].clear();break;}
     ind[e][g].push_back(k);
    }
   }
  }
  assert(positions.size()==10);
  auto rawPat=[&](unsigned e,unsigned g,U z)->int{
   if(ids[e].size()!=ind[e][g].size()||!(mem[z]>>g&1))return -1;
   unsigned s=0;for(unsigned j=0;j<ids[e].size();j++)s|=((co[g][z]>>ind[e][g][j])&1)<<j;return s;
  };
  std::array<unsigned,64> val{};
  for(unsigned u=0;u<64;u++)for(unsigned j=0;j<positions.size();j++)val[u]|=(__builtin_popcount(positions[j]&u)&1)<<j;
  std::map<unsigned,std::vector<unsigned>> groups;
  for(unsigned i=0;i<A.P.size();i++)groups[A.P[i].res].push_back(i);
  bool found=false,complete=true;
  W r0=0,r1=0,r2=0,nfiber=0,vis=0;unsigned wc=0;
  for(const auto &[z,own]:groups){
   assert(!z);
   const auto &V=own;
   std::array<std::array<W,128>,7> Need{};
   for(unsigned u=0;u<64;u++)for(unsigned e=0;e<7;e++)Need[e][(val[u]>>off[e])&((1<<ids[e].size())-1)]|=W(1)<<u;
   std::array<int,1024> enc;enc.fill(-1);for(unsigned u=0;u<64;u++)enc[val[u]]=u;

   std::unordered_map<Label,std::vector<unsigned>,Hlabel> idx;
   for(unsigned v=0;v<V.size();v++)idx[it(A.P[V[v]].p).q].push_back(v);
   auto dis=[](Pt a,Pt b){return (a>>16)!=(b>>16)&&(a&65535)!=(b&65535);};
   auto pd=[&](const Pair&a,const Pair&b){return dis(a.p,b.p)&&dis(a.p,b.q)&&dis(a.q,b.p)&&dis(a.q,b.q);};
   for(unsigned x=0;x<V.size()&&!found&&complete;x++)for(unsigned y=0;y<x&&!found&&complete;y++){
    if(cap&&++vis>cap){complete=false;break;}
    const auto &p=A.P[V[x]],&q=A.P[V[y]];
    if(p.raw==q.raw||!pd(p,q))continue;
    int a=enc[p.raw],b=enc[q.raw];assert(a>0&&b>0&&a!=b);
    if(!plane[a][b])continue;
    Mask g=join(p.G,q.G);if(!good(g))continue;
    r0++;
    const auto &u=it(p.p),&v=it(q.p);Label l;Leaf s;
    for(unsigned i=0;i<3;i++)l[i]=u.q[i]^v.q[i];
    for(unsigned i=0;i<7;i++)s[i]=u.X[i]^v.X[i];
    auto si=idx.find(l);if(si==idx.end())continue;
    for(unsigned i:si->second){
     if(i>=y)break;
     const auto &r=A.P[V[i]];
     if((!p.mark&&!q.mark&&!r.mark)||!pd(p,r)||!pd(q,r))continue;
     int c=enc[r.raw];assert(c>0);
     if(c==a||c==b||c==(a^b))continue;
     auto Gm=join(g,r.G);if(!good(Gm))continue;
     r1++;
     W can=0;
     for(W w=plane[a][b];w;w&=w-1){
      unsigned v=__builtin_ctzll(w);if(plane[a][b]>>(v^c)&1)can|=W(1)<<v;
     }
     can&=~((W(1)<<a)|(W(1)<<b)|(W(1)<<c)|(W(1)<<(a^b))|(W(1)<<(a^c))|(W(1)<<(b^c))|(W(1)<<(a^b^c))|1);
     if(!can)continue;
     const auto &k=it(r.p);
     for(unsigned e=0;e<7&&can;e++){
      const U z=s[e]^k.X[e];W V=0;
      for(W f=Gm[e]&mem[z];f;f&=f-1){int h=rawPat(e,__builtin_ctzll(f),z);if(h>=0)V|=Need[e][h];}
      can&=V;
     }
     if(!can)continue;
     r2++;found=true;wc=z;
     std::cout<<"witness "<<p.p<<' '<<p.q<<' '<<q.p<<' '<<q.q<<' '<<r.p<<' '<<r.q<<' '<<p.raw<<' '<<q.raw<<' '<<r.raw<<' '<<val[__builtin_ctzll(can)]<<'\n';
     break;
    }
   }
   if(found||!complete)break;
  }
  std::cout<<"result";for(auto f:A.F)std::cout<<' '<<f;
  std::cout<<' '<<A.w<<" options "<<A.P.size()<<" cap "<<cap<<" complete "<<complete<<" line "<<found<<" raw_coset "<<wc<<" pair tests "<<r0<<" unused fiber slots "<<nfiber<<" cross tests "<<r1<<" relaxed positives "<<r2<<'\n'<<std::flush;
 }
}
