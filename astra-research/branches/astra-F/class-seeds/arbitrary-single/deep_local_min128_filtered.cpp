#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
#include <cstdlib>
using U=__uint128_t;
static unsigned lead(U v){auto hi=uint64_t(v>>64);return hi?127-__builtin_clzll(hi):63-__builtin_clzll(uint64_t(v));}
static uint64_t mix(U v){uint64_t h=uint64_t(v)^(uint64_t(v>>64)*0xa0761d6478bd642fULL);h^=h>>23;h*=0x2127599bf4325c37ULL;return h^(h>>47);}

struct Hash {
 static constexpr unsigned sz=1<<19;
 std::vector<U> k=std::vector<U>(sz);
 std::vector<unsigned> v=std::vector<unsigned>(sz);
 static unsigned h(U a){return mix(a)&(sz-1);}
 inline unsigned get(U x)const{for(unsigned i=h(x);v[i];i=(i+1)&(sz-1))if(k[i]==x)return v[i];return 0;}
 void put(U x,unsigned y){for(unsigned i=h(x);;i=(i+1)&(sz-1))if(!v[i]||k[i]==x){k[i]=x;v[i]=y;return;}}
};
struct FrameHash{size_t operator()(const std::array<U,7>&A)const{uint64_t c=0xd65aa8bcf323ULL;for(U x:A)c=(c^mix(x))*0x9e3779b97f4a7c15ULL;return c;}};
using Record=std::array<unsigned,3>;
struct Row{
 U p[128]={};unsigned track[128]={};U pivots=0;
 bool put(U v,unsigned u){while(v){int j=lead(v);if(!p[j]){p[j]=v;track[j]=u;pivots|=U(1)<<j;return true;}v^=p[j];u^=track[j];}return false;}
 bool solve(U v,unsigned& u)const{u=0;while(v){int j=lead(v);if(!p[j])return false;v^=p[j];u^=track[j];}return true;}
 U red(U v)const{for(U b=pivots;b;){unsigned j=lead(b);b^=U(1)<<j;if(v>>j&1)v^=p[j];}return v;}
};
static unsigned ra,rb,rc,mode,a,b,want; static bool print_all,filtered;
static std::array<bool,512> legal_a{},legal_b{},legal_c{};
static Hash H;
static std::vector<Record> old;
static std::vector<std::vector<U>> G;
static std::vector<U> Q;
static std::vector<unsigned> L;
static std::array<U,9> T;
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
  for(unsigned i=0;i<want;i++){if(!C[i]||!legal_c[C[i]])return;f[i]=record(Y[i],C[i]);}
  ++decomps;
  bool disjoint=true;for(const auto&t:f)if(std::find(old.begin(),old.end(),t)!=old.end())disjoint=false;
  if(disjoint)++no_old;
  if(!disjoint&&!print_all)return;
  std::sort(f.begin(),f.end());
  if(!distinct.insert(f).second)std::abort();
  std::cout<<"NEW "<<want;for(const auto&t:f)for(unsigned y:t)std::cout<<" "<<y;std::cout<<"\n";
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
 ++capacity;
 std::sort(q.begin(),q.end());
 if(!seen.insert(q).second)return;
 ++selected;
 std::vector<U> D=G[0],Y;
 for(unsigned k:mark)if(k)D.insert(D.end(),G[k].begin(),G[k].end());
 check(D,0,Y,Row{});
}
int main(int argc,char**argv){
 if(argc!=8 && argc!=9)return 2;
 filtered=argc==9;
 mode=std::stoul(argv[1]);a=(mode+1)%3;b=(mode+2)%3;ra=std::stoul(argv[2]);rb=std::stoul(argv[3]);rc=std::stoul(argv[4]);want=std::stoul(argv[5]);old.resize(std::stoul(argv[6]));print_all=std::stoul(argv[7]);
 if(ra>9||rb>9||ra<5||rb<5||mode>2||rc+2!=want||rc>9)return 3;
 for(auto&t:old)for(unsigned &x:t)std::cin>>x;
 if(filtered){
  auto read=[](auto& v,unsigned n){unsigned w;std::cin>>w;for(unsigned i=0;i<w;i++){unsigned x;std::cin>>x;if(!x||x>=n||v[x])std::abort();v[x]=true;}};
  read(legal_a,1u<<ra);read(legal_b,1u<<rb);read(legal_c,1u<<rc);
 }else{legal_a.fill(true);legal_b.fill(true);legal_c.fill(true);}
 for(auto t:old)for(unsigned j=0;j<rc;j++)if(t[mode]>>j&1)T[j]^=mat(t[a],t[b]);
 Row P;for(unsigned i=0;i<rc;i++)if(!P.put(T[i],0))std::abort();
 std::vector<std::pair<U,U>> E;
 for(unsigned x=1;x<(1u<<ra);x++)if(legal_a[x])for(unsigned y=1;y<(1u<<rb);y++)if(legal_b[y]){U z=mat(x,y);E.emplace_back(P.red(z),z);}
 std::sort(E.begin(),E.end());
 G.emplace_back();Q.push_back(0);
 for(auto[q,z]:E){
  if(q!=Q.back()){Q.push_back(q);G.emplace_back();H.put(q,G.size()-1);}
  G.back().push_back(z);
 }
 for(const auto&g:G)L.push_back(g.size());
 const unsigned zc=G[0].size();L[0]=0;
 const unsigned n=Q.size();
 Row W0;unsigned zrank=0;
 for(U x:G[0])if(W0.put(x,0))++zrank;
 std::vector<unsigned> newrank(n,0);
 for(unsigned i=1;i<n;i++)if(L[i]>=2){
  Row V;for(unsigned j=1;j<L[i];j++)if(V.put(W0.red(G[i][0]^G[i][j]),0))++newrank[i];
 }
 // Exact pairspace quota 0/1/2; check all solutions up to rc+2.
 std::vector<U> Y;
 want=rc;check(G[0],0,Y,Row{});
 want=rc+1;
 for(unsigned i=1;i<n;i++)if(zc+L[i]>=want){
  std::vector<U>D=G[0];D.insert(D.end(),G[i].begin(),G[i].end());check(D,0,Y,Row{});
 }
 want=rc+2;
 for(unsigned i=1;i<n;i++){
  if(zrank+3<want && !newrank[i])continue;
  for(unsigned j=1;j<n;j++){
   if(j==i)continue;
   U x=Q[i],y=Q[j],z=x^y;unsigned k=H.get(z);
   if(zc+L[i]+L[j]+L[k]<want || zrank+2+bool(k)+newrank[i]+newrank[j]+newrank[k]<want)continue;
   std::array<U,7> key{x,y,z,0,0,0,0};std::sort(key.begin(),key.end());
   if(!seen.insert(key).second)continue;
   ++selected;
   std::vector<U>D=G[0];D.insert(D.end(),G[i].begin(),G[i].end());D.insert(D.end(),G[j].begin(),G[j].end());
   if(k)D.insert(D.end(),G[k].begin(),G[k].end());
   check(D,0,Y,Row{});
  }
 }
 std::cout<<"summary "<<n-1<<" "<<zc<<" "<<lines<<" "<<heavy_pairs<<" "<<heavy_single<<" "<<capacity<<" "<<selected<<" "<<bases<<" "<<decomps<<" "<<no_old<<"\n";
}
