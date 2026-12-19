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
static std::vector<unsigned> L,novel;
static unsigned core_rank;
static bool has_ambient=false,filtered=false;
static std::array<bool,256> legal_a{},legal_b{},legal_c{};
static Row ambient;
static std::vector<bool> really_heavy;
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
  for(unsigned i=0;i<want;i++){if(!C[i]||!legal_c[C[i]])return;f[i]=record(Y[i],C[i]);}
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
static bool essential_ok(const std::vector<U>&D){
 if(D.size()>128)return true;
 using W=__uint128_t;
 U pivot[64]={};W coord[64]={},dep=0;
 unsigned rank=0;
 for(unsigned i=0;i<D.size();i++){
  U v=D[i];W code=W(1)<<i;
  while(v){
   unsigned j=63-__builtin_clzll(v);
   if(!pivot[j]){pivot[j]=v;coord[j]=code;++rank;break;}
   v^=pivot[j];code^=coord[j];
  }
  if(!v)dep|=code;
 }
 if(rank<want)return false;
 if(rank>want)std::abort();
 W q=0;std::array<W,9> C{};
 for(unsigned i=0;i<rc;i++){
  U v=T[i];
  while(v){
   unsigned j=63-__builtin_clzll(v);
   if(!pivot[j])return false;
   v^=pivot[j];C[i]^=coord[j];
  }
  q|=C[i];
 }
 for(unsigned i=0;i<D.size();i++)if(!(dep>>i&1)){
  if(!(q>>i&1))return false;
  unsigned c=0;
  for(unsigned j=0;j<rc;j++)if(C[j]>>i&1)c|=1u<<j;
  if(!legal_c[c])return false;
  if(!print_all && std::find(old.begin(),old.end(),record(D[i],c))!=old.end())return false;
 }
 return true;
}
static void add(U u,U v,U w,bool triangle){
 std::array<U,7> q{u,v,u^v,w,u^w,v^w,u^v^w};
 std::array<unsigned,7> mark{};unsigned sz=G[0].size(),active=0;
 for(unsigned i=0;i<7;i++){unsigned k=H.get(q[i]);mark[i]=k;sz+=L[k];if(k)active++;}
 if(sz<want||(triangle?active<5:active>4))return;
 unsigned novelty=core_rank+active;
 for(unsigned k:mark)novelty+=novel[k];
 if(novelty<want)return;
 if(has_ambient){
  const unsigned req=active==7?1:(active==6?2:3);
  unsigned real=0;for(unsigned k:mark)if(k && really_heavy[k])++real;
  if(active<4||real<req)return;
  if(active==4)for(unsigned i=0;i<7;i++)if(mark[i])
   for(unsigned j=i+1;j<7;j++)if(mark[j] && H.get(q[i]^q[j]))return;
 }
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
   if(novel[mark[i]])hv.push_back(q[i]);else lt.push_back(q[i]);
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
 if(!essential_ok(D))return;
 if(has_ambient){
  Row V;unsigned qdim=0;
  for(U x:D)if(V.put(ambient.red(x),0))++qdim;
  if(qdim!=3)return;
 }
 check(D,0,Y,Row{});
}
// A quotient line is exactly an unordered triple of nonzero labels whose
// rank-one representatives sum to an element of the native slice space.
struct Fact{
 unsigned n=0;
 unsigned x[4]={},y[4]={};
};
static Fact factor(U w){
 Fact f{};
 unsigned V[16]={};
 for(unsigned i=0;i<ra;i++){
  unsigned b=(w>>(i*rb))&((1u<<rb)-1),t=0;
  if(!b)continue;
  for(unsigned j=0;j<(1u<<f.n);j++)if(V[j]==b){t=j;break;}
  if(!t){
   if(f.n==3){f.n=4;return f;}
   f.y[f.n]=b;
   for(unsigned j=0;j<(1u<<f.n);j++)V[j|(1u<<f.n)]=V[j]^b;
   t=1u<<f.n++;
  }
  while(t){unsigned j=__builtin_ctz(t);t^=1u<<j;f.x[j]|=1u<<i;}
 }
 return f;
}
static std::vector<std::array<unsigned,3>> lowrank_lines(const Row&P){
 const unsigned A=1u<<ra,B=1u<<rb,trimA=A-1,trimB=B-1;
 std::vector<unsigned> lab(A*B);
 for(unsigned x=1;x<A;x++)if(legal_a[x])for(unsigned y=1;y<B;y++)if(legal_b[y])lab[x*B+y]=H.get(P.red(mat(x,y)));
 std::vector<U> v;
 auto put=[&](unsigned a,unsigned b,unsigned c){
  if(!a||!b||!c||a==b||b==c||a==c)return;
  if(a>b)std::swap(a,b);if(b>c)std::swap(b,c);if(a>b)std::swap(a,b);
  v.push_back((U(c)<<32)|(U(b)<<16)|a);
 };
 for(unsigned x=1;x<A;x++)
  for(unsigned y=1;y<B;y++)for(unsigned z=y+1;z<B;z++)if((y^z)>z)
   put(lab[x*B+y],lab[x*B+z],lab[x*B+(y^z)]);
 for(unsigned y=1;y<B;y++)
  for(unsigned x=1;x<A;x++)for(unsigned z=x+1;z<A;z++)if((x^z)>z)
   put(lab[x*B+y],lab[z*B+y],lab[(x^z)*B+y]);
 unsigned ct[4]={};
 for(unsigned s=1;s<(1u<<rc);s++){
  U w=0;for(unsigned i=0;i<rc;i++)if(s>>i&1)w^=T[i];
  Fact g=factor(w);if(!g.n||g.n>3)continue;
  ++ct[g.n];
  std::vector<unsigned>X,Y;
  std::array<bool,256> cx{},cy{};
  for(unsigned t=1;t<(1u<<g.n);t++){
   unsigned x=0,y=0;
   for(unsigned j=0;j<g.n;j++)if(t>>j&1){x^=g.x[j];y^=g.y[j];}
   X.push_back(x);Y.push_back(y);cx[x]=cy[y]=true;
  }
  auto try1=[&](unsigned x,unsigned y){
   const unsigned p=x*B+y,k=lab[p];if(!k)return;
   Fact f=factor(w^mat(x,y));if(!f.n||f.n>2)return;
   auto emit=[&](unsigned u,unsigned v,unsigned z,unsigned h){
    unsigned b=u*B+v,c=z*B+h;if(p>=b||p>=c)return;put(k,lab[b],lab[c]);
   };
   if(f.n==1){
    const unsigned u=f.x[0],v=f.y[0];
    for(unsigned b=1;b<B;b++)if(b<(b^v))emit(u,b,u,b^v);
    for(unsigned a=1;a<A;a++)if(a<(a^u))emit(a,v,a^u,v);
   }else{
    const unsigned u=f.x[0],v=f.y[0],z=f.x[1],h=f.y[1];
    emit(u,v,z,h);emit(u,v^h,u^z,h);emit(z,v^h,u^z,v);
   }
  };
  if(g.n==1){
   for(unsigned x=1;x<A;x++)for(unsigned y=1;y<B;y++)try1(x,y);
  }else if(g.n==2){
   for(unsigned x:X)for(unsigned y=1;y<B;y++)try1(x,y);
   for(unsigned y:Y)for(unsigned x=1;x<A;x++)if(!cx[x])try1(x,y);
  }else for(unsigned x:X)for(unsigned y:Y)try1(x,y);
 }
 std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());
 std::vector<std::array<unsigned,3>> out;out.reserve(v.size());
 for(U a:v)out.push_back({unsigned(a&65535),unsigned((a>>16)&65535),unsigned(a>>32)});
 std::sort(out.begin(),out.end());
 std::cerr<<"native low ranks "<<ct[1]<<" "<<ct[2]<<" "<<ct[3]<<" quotient lines "<<out.size()<<"\n";
 return out;
}
int main(int argc,char**argv){
 if(argc!=8 && argc!=9)return 2;
 has_ambient=false;filtered=argc==9;
 mode=std::stoul(argv[1]);a=(mode+1)%3;b=(mode+2)%3;ra=std::stoul(argv[2]);rb=std::stoul(argv[3]);rc=std::stoul(argv[4]);want=std::stoul(argv[5]);old.resize(std::stoul(argv[6]));print_all=std::stoul(argv[7]);
 if(ra>8||rb>8||ra<5||rb<5||mode>2||rc+3!=want)return 3;
 for(auto&t:old)for(unsigned &x:t)std::cin>>x;
 if(filtered){
  auto read=[](auto& v,unsigned n){unsigned w;std::cin>>w;for(unsigned i=0;i<w;i++){unsigned x;std::cin>>x;if(!x||x>=n||v[x])std::abort();v[x]=true;}};
  read(legal_a,1u<<ra);read(legal_b,1u<<rb);read(legal_c,1u<<rc);
 }else{legal_a.fill(true);legal_b.fill(true);legal_c.fill(true);}
 if(has_ambient){unsigned z;std::cin>>z;for(unsigned i=0;i<z;i++){U x;std::cin>>x;if(!ambient.put(x,0))std::abort();}}
 
 for(auto t:old)for(unsigned j=0;j<rc;j++)if(t[mode]>>j&1)T[j]^=mat(t[a],t[b]);
 Row P;for(unsigned i=0;i<rc;i++)if(!P.put(T[i],0)||(has_ambient&&ambient.red(T[i])))std::abort();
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
 really_heavy.resize(G.size(),false);
 if(has_ambient)for(unsigned j=1;j<G.size();j++)if(L[j]>=2){
  for(unsigned s=0;s<L[j]&&!really_heavy[j];s++)for(unsigned t=s+1;t<L[j];t++){
   if(factor(G[j][s]^G[j][t]).n==2){really_heavy[j]=true;break;}
  }
 }
 
 const unsigned n=Q.size();
 Row W;
 for(U x:G[0])if(W.put(x,0))++core_rank;
 novel.assign(n,0);
 for(unsigned i=1;i<n;i++)if(L[i]>=2){
  Row V;
  for(unsigned j=1;j<L[i];j++)if(V.put(W.red(G[i][0]^G[i][j]),0))++novel[i];
 }
 unsigned h=0,h2=0;for(unsigned x:novel)if(x){++h;if(x>=2)++h2;}
 std::cerr<<"native rank "<<core_rank<<" productive "<<h<<" productive2 "<<h2<<"\n";
 std::vector<std::vector<unsigned>> Adj(n);
 std::vector<unsigned> heavy;
 std::vector<std::array<unsigned,3>> Lines;
 unsigned maxweight=0;
 for(unsigned i=1;i<n;i++)if(L[i]>=2){if(novel[i])heavy.push_back(i);maxweight=std::max(maxweight,L[i]);}
 Lines=lowrank_lines(P);
 std::vector<std::vector<unsigned>> AdjHeavy(n);
 for(auto [i,j,k]:Lines){
  Adj[i].push_back(j);Adj[i].push_back(k);
  Adj[j].push_back(i);Adj[j].push_back(k);
  Adj[k].push_back(i);Adj[k].push_back(j);
  if(L[i]>=2){AdjHeavy[j].push_back(i);AdjHeavy[k].push_back(i);}
  if(L[j]>=2){AdjHeavy[i].push_back(j);AdjHeavy[k].push_back(j);}
  if(L[k]>=2){AdjHeavy[i].push_back(k);AdjHeavy[j].push_back(k);}
 }
#ifdef CHECK_LINES
 size_t oldlines=0;
 for(unsigned i=1;i<n;i++)for(unsigned j=i+1;j<n;j++){
  const unsigned k=H.get(Q[i]^Q[j]);if(k<=j)continue;
  if(!std::binary_search(Lines.begin(),Lines.end(),std::array<unsigned,3>{i,j,k}))std::abort();
  ++oldlines;
 }
 if(oldlines!=Lines.size())std::abort();
#endif
 lines=Lines.size();
 for(auto ss:Lines){
  const unsigned i=ss[0],j=ss[1],k=ss[2];
  U x=Q[i],y=Q[j],z=Q[k];
  Row rr;unsigned base=0;
  for(unsigned u:{0u,i,j,k})for(U x:G[u])if(rr.put(x,0))++base;
  if(base+4*maxweight<want)continue;
  const bool needs_heavy=base+4<want;
  const auto& adjacency=needs_heavy?AdjHeavy:Adj;
  std::sort(ss.begin(),ss.end(),[&](unsigned a,unsigned b){return adjacency[a].size()<adjacency[b].size();});
  for(unsigned d=0;d<3;d++)for(unsigned h:adjacency[ss[d]]){
   U w=Q[h];if(w==x||w==y||w==z)continue;
   if(d>0 && H.get(w^Q[ss[0]]))continue;
   if(d>1 && H.get(w^Q[ss[1]]))continue;
   unsigned p=H.get(w^x),q=H.get(w^y),r=H.get(w^z);
   auto smaller=[&](unsigned j){return j && j<h && (!needs_heavy || L[j]>=2);};
   if(smaller(p)||smaller(q)||smaller(r))continue;
   if(base+L[h]+L[p]+L[q]+L[r]<want)continue;
   add(x,y,w,true);
  }
  // With only one active in the outside affine coset there are four
  // occupied points overall, so this is already covered by the heavy phase.
 }
 // At most four occupied points: because zc<=3, at least one is heavy.
 // Two heavy points can serve as independent anchors; with exactly one
 // heavy, it must itself have enough weight for feasibility.
 if(core_rank+4>=want){std::cerr<<"UNSUPPORTED occupancy\n";return 4;}
 unsigned mx=0;
 for(unsigned i=1;i<n;i++)mx=std::max(mx,L[i]);
 std::vector<std::vector<unsigned>> eligible(mx+1);
 for(unsigned lev=1;lev<=mx;lev++)for(unsigned k=1;k<n;k++)if(L[k]>=lev)eligible[lev].push_back(k);
 for(unsigned i:heavy){
  for(unsigned j:heavy)if(j>i){
   ++heavy_pairs;U x=Q[i],y=Q[j],z=x^y;unsigned z0=H.get(z);
   if(z0 && novel[z0] && z0<j)continue; // a smaller heavy pair is canonical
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
  if(core_rank+novel[i]+4<want || zc+L[i]+3<want)continue;
  ++heavy_single;
  for(unsigned j=1;j<n;j++)if(j!=i && !novel[j]){
   U x=Q[i],y=Q[j],z=x^y;
   for(unsigned k=j+1;k<n;k++){U w=Q[k];if(novel[k]||w==x||w==y||w==z)continue;add(x,y,w,false);}
  }
 }
 std::cout<<"summary "<<n-1<<" "<<zc<<" "<<lines<<" "<<heavy_pairs<<" "<<heavy_single<<" "<<capacity<<" "<<selected<<" "<<bases<<" "<<decomps<<" "<<no_old<<"\n";
}
