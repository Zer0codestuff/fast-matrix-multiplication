#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
#include <cstdlib>
using U=uint64_t;
struct Hash {
 static constexpr unsigned sz=1<<17;
 std::vector<U> k=std::vector<U>(sz);
 std::vector<unsigned> v=std::vector<unsigned>(sz);
 static unsigned h(U a){a^=a>>23;a*=0x2127599bf4325c37ULL;a^=a>>47;return a&(sz-1);}
 inline unsigned get(U x)const{for(unsigned i=h(x);v[i];i=(i+1)&(sz-1))if(k[i]==x)return v[i];return 0;}
 void put(U x,unsigned y){for(unsigned i=h(x);;i=(i+1)&(sz-1))if(!v[i]||k[i]==x){k[i]=x;v[i]=y;return;}}
};
struct FrameHash{size_t operator()(const std::array<U,7>&A)const{U c=0xd65aa8bcf323ULL;for(U x:A)c=(c^x)*0x9e3779b97f4a7c15ULL;return c;}};
using Record=std::array<unsigned,3>;
struct Row{
 U p[64]={};unsigned track[64]={};
 bool put(U v,unsigned u){while(v){int j=63-__builtin_clzll(v);if(!p[j]){p[j]=v;track[j]=u;return true;}v^=p[j];u^=track[j];}return false;}
 bool solve(U v,unsigned& u)const{u=0;while(v){int j=63-__builtin_clzll(v);if(!p[j])return false;v^=p[j];u^=track[j];}return true;}
 U red(U v)const{for(int j=63;j>=0;--j)if((v>>j&1)&&p[j])v^=p[j];return v;}
};
static unsigned ra,rb,rc,mode,a,b,want; static bool print_all;
static Hash H;
static std::vector<Record> old;
static std::vector<std::vector<U>> G;
static std::vector<U> Q;
static std::vector<unsigned> L,heavy_flags;static std::unordered_set<U> forbidden;
static std::array<U,8> T;
static std::unordered_set<std::array<U,7>,FrameHash> seen;
static uint64_t lines,capacity,selected,bases,decomps,no_old,heavy_pairs,heavy_single;
static std::set<std::vector<Record>> distinct;
static U mat(unsigned x,unsigned y){U z=0;for(unsigned i=0;i<ra;i++)if(x>>i&1)z|=U(y)<<(i*rb);return z;}
static Record record(U z,unsigned c){
 unsigned x=0,y=0;
 for(unsigned i=0;i<ra;i++){unsigned f=(z>>(i*rb))&((1u<<rb)-1);if(f){x|=1u<<i;if(y && y!=f)std::abort();y=f;}}
 Record r{};r[a]=x;r[b]=y;r[mode]=c;return r;
}
static void check(const std::vector<U>&D,unsigned j,std::vector<U>&Y,const Row&P){
 if(Y.size()==want){
  ++bases;
  std::array<unsigned,16> C{};
  for(unsigned i=0;i<rc;i++){
   unsigned x;if(!P.solve(T[i],x))return;
   while(x){int k=__builtin_ctz(x);x^=1u<<k;C[k]|=1u<<i;}
  }
  std::vector<Record> f(want);
  for(unsigned i=0;i<want;i++){if(!C[i])return;f[i]=record(Y[i],C[i]);}
  ++decomps;
  bool disjoint=true;for(const auto&t:f)if(std::find(old.begin(),old.end(),t)!=old.end())disjoint=false;
  if(disjoint)++no_old;
  if(!disjoint&&!print_all)return;
  std::sort(f.begin(),f.end());
  if(!distinct.insert(f).second)std::abort();
  std::cout<<"NEW";for(const auto&t:f)for(unsigned y:t)std::cout<<" "<<y;std::cout<<"\n";
  return;
 }
 for(;D.size()-j+Y.size()>=want;++j){
  Row V=P;if(!V.put(D[j],1u<<Y.size()))continue;
  Y.push_back(D[j]);check(D,j+1,Y,V);Y.pop_back();
 }
}
static void add(U u,U v,U w,bool triangle){
 std::array<U,7> q{u,v,u^v,w,u^w,v^w,u^v^w};
 std::array<unsigned,7> mark{};unsigned sz=G[0].size(),active=0;
 for(unsigned i=0;i<7;i++){unsigned k=H.get(q[i]);mark[i]=k;sz+=L[k];if(k)active++;}
 if(sz<want||(triangle?active<5:active>4))return;
 for(U x:q)if(forbidden.count(x))return;
 if(active<4)return;
 unsigned heav=0;U zz=0;
 for(unsigned i=0;i<7;i++)if(mark[i]){heav+=heavy_flags[mark[i]];zz^=q[i];}
 if((active<=5&&heav<3)||(active==6&&heav<2)||!heav)return;
 if(active==4&&zz)return; // four active need an affine cap

 ++capacity;
 if(triangle){
  std::array<U,7> W{};
  unsigned count=0;
  for(unsigned i=0;i<7;i++)if(mark[i])W[count++]=q[i];
  std::sort(W.begin(),W.begin()+count);
  std::pair<U,U> best{u,v};
  for(unsigned i=0;i<count && W[i]<=u;i++)for(unsigned j=i+1;j<count;j++){
   if(std::pair<U,U>{W[i],W[j]}>=best)break;
   U z=W[i]^W[j];
   if(z>W[j] && std::binary_search(W.begin()+j+1,W.begin()+count,z))return;
  }
 }else{
  std::vector<U> hv,lt;
  for(unsigned i=0;i<7;i++)if(mark[i]){
   if(L[mark[i]]>=2)hv.push_back(q[i]);else lt.push_back(q[i]);
  }
  std::sort(hv.begin(),hv.end());std::sort(lt.begin(),lt.end());
  if(hv.size()>=2){
   if(u!=hv[0]||v!=hv[1])return;
   for(unsigned i=4;i<7;i++)if(mark[i]&&q[i]<w)return;
  }else{
   if(hv.size()!=1||u!=hv[0])std::abort();
   for(unsigned i=0;i<lt.size();i++)for(unsigned j=i+1;j<lt.size();j++){
    if(std::pair<U,U>{lt[i],lt[j]}<std::pair<U,U>{v,w}&&(lt[i]^lt[j])!=u)return;
   }
  }
 }
 ++selected;
 std::vector<U> D=G[0],Y;
 for(unsigned k:mark)if(k)D.insert(D.end(),G[k].begin(),G[k].end());
 // All D are in the inverse image of a 3-space modulo the native slices:
 // rank(D) <= want. If strict, no basis of want can possibly occur.
 Row B;unsigned rk=0;for(U x:D)if(B.put(x,0) && ++rk==want)break;
 if(rk!=want)return;
 check(D,0,Y,Row{});
}
int main(int argc,char**argv){
 if(argc!=8)return 2;
 mode=std::stoul(argv[1]);a=(mode+1)%3;b=(mode+2)%3;ra=std::stoul(argv[2]);rb=std::stoul(argv[3]);rc=std::stoul(argv[4]);want=std::stoul(argv[5]);old.resize(std::stoul(argv[6]));print_all=std::stoul(argv[7]);
 if(ra>7||rb>7||ra<5||rb<5||mode>2||rc+3!=want)return 3;
 for(auto&t:old)for(unsigned &x:t)std::cin>>x;
 for(auto t:old)for(unsigned j=0;j<rc;j++)if(t[mode]>>j&1)T[j]^=mat(t[a],t[b]);
 Row P;for(unsigned i=0;i<rc;i++)if(!P.put(T[i],0))std::abort();
 std::vector<std::pair<U,U>> E;
 for(unsigned x=1;x<(1u<<ra);x++)for(unsigned y=1;y<(1u<<rb);y++){U z=mat(x,y);E.emplace_back(P.red(z),z);}
 std::sort(E.begin(),E.end());
 G.emplace_back();Q.push_back(0);
 for(auto[q,z]:E){
  if(q!=Q.back()){Q.push_back(q);G.emplace_back();H.put(q,G.size()-1);}
  G.back().push_back(z);
 }
 for(const auto&g:G)L.push_back(g.size());
 if(want+1!=old.size())std::abort();
 forbidden.insert(0);
 for(const auto&t:old){
  U z=P.red(mat(t[a],t[b]));
  std::vector<U> y;
  for(U v:forbidden)y.push_back(v^z);
  for(U v:y)forbidden.insert(v);
 }
 if(forbidden.size()!=(1u<<(old.size()-rc)))std::abort();
 for(const auto&g:G){
  unsigned flag=0;
  for(unsigned i=0;i<g.size();i++)for(unsigned j=i+1;j<g.size();j++){
   auto l=record(g[i],0),r=record(g[j],0);
   if(l[a]!=r[a]&&l[b]!=r[b])flag=1;
  }
  heavy_flags.push_back(flag);
 }
 const unsigned zc=G[0].size();L[0]=0;
 const unsigned n=Q.size();
 std::vector<std::vector<unsigned>> Adj(n);
 std::vector<unsigned> heavy;
 std::vector<std::array<unsigned,3>> Lines;
 unsigned maxweight=0;
 for(unsigned i=1;i<n;i++)if(L[i]>=2){heavy.push_back(i);maxweight=std::max(maxweight,L[i]);}
 for(unsigned i=1;i<n;i++)for(unsigned j=i+1;j<n;j++){
  unsigned k=H.get(Q[i]^Q[j]);if(k<=j)continue;
  Lines.push_back({i,j,k});
  Adj[i].push_back(j);Adj[i].push_back(k);
  Adj[j].push_back(i);Adj[j].push_back(k);
  Adj[k].push_back(i);Adj[k].push_back(j);
 }
 lines=Lines.size();
 for(auto ss:Lines){
  const unsigned i=ss[0],j=ss[1],k=ss[2];
  U x=Q[i],y=Q[j],z=Q[k];
  Row rr;unsigned base=0;
  for(unsigned u:{0u,i,j,k})for(U x:G[u])if(rr.put(x,0))++base;
  std::sort(ss.begin(),ss.end(),[&](unsigned a,unsigned b){return Adj[a].size()<Adj[b].size();});
  for(unsigned d=0;d<3;d++)for(unsigned h:Adj[ss[d]]){
   U w=Q[h];if(w==x||w==y||w==z)continue;
   if(d>0 && H.get(w^Q[ss[0]]))continue;
   if(d>1 && H.get(w^Q[ss[1]]))continue;
   unsigned p=H.get(w^x),q=H.get(w^y),r=H.get(w^z);
   if((p && p<h)||(q && q<h)||(r && r<h))continue;
   if(base+L[h]+L[p]+L[q]+L[r]<want)continue;
   add(x,y,w,true);
  }
  // With only one active in the outside affine coset there are four
  // occupied points overall, so this is already covered by the heavy phase.
 }
 // At most four occupied points: because zc<=3, at least one is heavy.
 // Two heavy points can serve as independent anchors; with exactly one
 // heavy, it must itself have enough weight for feasibility.
 if(zc+4>=want)std::abort();
 unsigned mx=0;
 for(unsigned i=1;i<n;i++)mx=std::max(mx,L[i]);
 std::vector<std::vector<unsigned>> eligible(mx+1);
 for(unsigned lev=1;lev<=mx;lev++)for(unsigned k=1;k<n;k++)if(L[k]>=lev)eligible[lev].push_back(k);
 for(unsigned i:heavy){
  for(unsigned j:heavy)if(j>i){
   ++heavy_pairs;U x=Q[i],y=Q[j],z=x^y;unsigned z0=H.get(z);
   if(z0 && L[z0]>=2 && z0<j)continue; // a smaller heavy pair is canonical
   Row R;unsigned rank=0;
   for(U w:G[0])if(R.put(w,0))++rank;
   for(U w:G[i])if(R.put(w,0))++rank;
   for(U w:G[j])if(R.put(w,0))++rank;
   if(z0)for(U w:G[z0])if(R.put(w,0))++rank;
   unsigned need=want-rank;
   if(z0){
    // Full line has three active classes, so the low-occupancy case
    // permits exactly one additional class. Its available dyads must
    // span at least the rank deficit.
    if(need>mx)continue;
    for(unsigned k:eligible[need]){
     U w=Q[k];if(w==x||w==y||w==z)continue;
     if(H.get(w^x)||H.get(w^y)||H.get(w^z))continue;
     add(x,y,w,false);
    }
   }else{
    if(need>2*mx)continue;
    unsigned required=need>mx?need-mx:1;
    for(unsigned k:eligible[required]){
     U w=Q[k];if(w==x||w==y)continue;
     unsigned p=H.get(w^x),q=H.get(w^y),r=H.get(w^z);
     if((p && p<k)||(q && q<k)||(r && r<k))continue;
     unsigned occ=bool(p)+bool(q)+bool(r);
     if(occ>1 || L[k]+L[p]+L[q]+L[r]<need)continue;
     add(x,y,w,false);
    }
   }
  }
  if(zc+L[i]+3<want)continue;
  ++heavy_single;
  for(unsigned j=1;j<n;j++)if(j!=i && L[j]==1){
   U x=Q[i],y=Q[j],z=x^y;
   for(unsigned k=j+1;k<n;k++){U w=Q[k];if(L[k]!=1||w==x||w==y||w==z)continue;add(x,y,w,false);}
  }
 }
 std::cout<<"summary "<<n-1<<" "<<zc<<" "<<lines<<" "<<heavy_pairs<<" "<<heavy_single<<" "<<capacity<<" "<<selected<<" "<<bases<<" "<<decomps<<" "<<no_old<<"\n";
}
