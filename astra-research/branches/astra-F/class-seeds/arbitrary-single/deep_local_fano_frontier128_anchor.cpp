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
static unsigned lead(U v){
 const uint64_t hi=uint64_t(v>>64);
 return hi?127-__builtin_clzll(hi):63-__builtin_clzll(uint64_t(v));
}
static uint64_t mix(U v){
 uint64_t a=uint64_t(v)^(uint64_t(v>>64)*0xa0761d6478bd642fULL);
 a^=a>>23;a*=0x2127599bf4325c37ULL;a^=a>>47;
 return a;
}
static U read128(){
 std::string x;std::cin>>x;U a=0;
 for(char d:x){if(d<'0'||d>'9')std::abort();a=a*10+unsigned(d-'0');}
 return a;
}
struct Hash {
 unsigned mask=0;
 std::vector<U> k;
 std::vector<unsigned> v;
 void init(unsigned n){unsigned sz=16;while(sz<2*n+2)sz<<=1;mask=sz-1;k.assign(sz,0);v.assign(sz,0);}
 unsigned h(U a)const{return mix(a)&mask;}
 inline unsigned get(U x)const{for(unsigned i=h(x);v[i];i=(i+1)&mask)if(k[i]==x)return v[i];return 0;}
 void put(U x,unsigned y){for(unsigned i=h(x);;i=(i+1)&mask)if(!v[i]||k[i]==x){k[i]=x;v[i]=y;return;}}
};
struct FrameHash{size_t operator()(const std::array<U,7>&A)const{uint64_t c=0xd65aa8bcf323ULL;for(U x:A)c=(c^mix(x))*0x9e3779b97f4a7c15ULL;return c;}};
using Record=std::array<unsigned,3>;
struct Row{
 U p[128]={};unsigned track[128]={}; U pivots=0;
 bool put(U v,unsigned u){while(v){int j=lead(v);if(!p[j]){p[j]=v;track[j]=u;pivots|=U(1)<<j;return true;}v^=p[j];u^=track[j];}return false;}
 bool solve(U v,unsigned& u)const{u=0;while(v){int j=lead(v);if(!p[j])return false;v^=p[j];u^=track[j];}return true;}
 U red(U v)const{
 for(U b=pivots;b;){unsigned j=lead(b);b^=U(1)<<j;if(v>>j&1)v^=p[j];}
 return v;
 }
};
static unsigned ra,rb,rc,mode,a,b,want; static bool print_all;
static Hash H;
static std::vector<Record> old;
static std::vector<std::vector<U>> G;
static std::vector<U> Q;
static std::vector<unsigned> L,novel;
static unsigned core_rank;
static bool has_ambient=false,filtered=false;
struct UHash{size_t operator()(U a)const{return mix(a);}};
static std::array<bool,1024> allow_a{},allow_b{},allow_c{};
static Row ambient;
static std::vector<bool> really_heavy;
static std::array<U,10> T;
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
  for(unsigned i=0;i<want;i++){if(!C[i]||!allow_c[C[i]])return;f[i]=record(Y[i],C[i]);}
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
 U pivot[128]={};W coord[128]={},dep=0;
 unsigned rank=0;
 for(unsigned i=0;i<D.size();i++){
  U v=D[i];W code=W(1)<<i;
  while(v){
   unsigned j=lead(v);
   if(!pivot[j]){pivot[j]=v;coord[j]=code;++rank;break;}
   v^=pivot[j];code^=coord[j];
  }
  if(!v)dep|=code;
 }
 if(rank<want)return false;
 if(rank>want)std::abort();
 W q=0;std::array<W,10> C{};
 for(unsigned i=0;i<rc;i++){
  U v=T[i];
  while(v){
   unsigned j=lead(v);
   if(!pivot[j])return false;
   v^=pivot[j];C[i]^=coord[j];
  }
  q|=C[i];
 }
 for(unsigned i=0;i<D.size();i++)if(!(dep>>i&1)){
  if(!(q>>i&1))return false;
  unsigned c=0;
  for(unsigned j=0;j<rc;j++)if(C[j]>>i&1)c|=1u<<j;
  if(!allow_c[c])return false;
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
 if(!triangle && has_ambient){
  std::vector<U> hv;
  for(unsigned i=0;i<7;i++)if(mark[i] && really_heavy[mark[i]])hv.push_back(q[i]);
  std::sort(hv.begin(),hv.end());
  if(hv.size()<3 || u!=hv[0]||v!=hv[1]||w!=hv[2])return;
 }else if(!triangle){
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
 if(rk!=want||!essential_ok(D))return;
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
 for(unsigned x=1;x<A;x++)for(unsigned y=1;y<B;y++)lab[x*B+y]=H.get(P.red(mat(x,y)));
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
 if(argc!=9 && argc!=10)return 2;
 has_ambient=true;filtered=argc==10;
 mode=std::stoul(argv[1]);a=(mode+1)%3;b=(mode+2)%3;ra=std::stoul(argv[2]);rb=std::stoul(argv[3]);rc=std::stoul(argv[4]);want=std::stoul(argv[5]);old.resize(std::stoul(argv[6]));print_all=std::stoul(argv[7]);
 if(!has_ambient||ra>10||rb>10||ra<5||rb<5||mode>2||rc>10||rc+3!=want)return 3;
 for(auto&t:old)for(unsigned &x:t)std::cin>>x;
 if(has_ambient){unsigned z;std::cin>>z;for(unsigned i=0;i<z;i++){U x=read128();if(!ambient.put(x,0))std::abort();}}
 
 for(auto t:old)for(unsigned j=0;j<rc;j++)if(t[mode]>>j&1)T[j]^=mat(t[a],t[b]);
 Row P;for(unsigned i=0;i<rc;i++)if(!P.put(T[i],0)||(has_ambient&&ambient.red(T[i])))std::abort();
 const unsigned nA=1u<<ra,nB=1u<<rb,nC=1u<<rc;
 unsigned wa=nA-1,wb=nB-1,wc=nC-1;
 if(filtered){
  auto read=[&](auto &v,unsigned n)->unsigned{
   unsigned w;std::cin>>w;
   for(unsigned j=0;j<w;j++){unsigned a;std::cin>>a;if(!a||a>=n||v[a])std::abort();v[a]=true;}
   return w;
  };
  wa=read(allow_a,nA);wb=read(allow_b,nB);wc=read(allow_c,nC);
 }else{
  allow_a.fill(true);allow_b.fill(true);allow_c.fill(true);
 }
 H.init(wa*wb);

 std::vector<std::pair<U,U>> E;E.reserve(wa*wb);
 std::array<U,1024> reduce{};
 U rbasis[10]={};U dbasis[10]={};
 for(unsigned x=1;x<nA;x++)if(allow_a[x]){
   for(unsigned j=0;j<rb;j++){dbasis[j]=mat(x,1u<<j);rbasis[j]=P.red(dbasis[j]);}
   std::array<U,1024> raw{};
   for(unsigned y=1;y<nB;y++){
     const unsigned j=__builtin_ctz(y), w=y&(y-1);
     raw[y]=raw[w]^dbasis[j];reduce[y]=reduce[w]^rbasis[j];
     if(allow_b[y])E.emplace_back(reduce[y],raw[y]);
   }
 }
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
 std::vector<unsigned> heavy;
 unsigned maxweight=0;
 for(unsigned i=1;i<n;i++){
  if(really_heavy[i])heavy.push_back(i);
  maxweight=std::max(maxweight,L[i]);
 }
  const unsigned A=1u<<ra,B=1u<<rb;
  const bool factor_adjacency=n>20000;
  std::vector<unsigned> lab(factor_adjacency?A*B:0);
  if(factor_adjacency)for(const auto &[q,d]:E)if(q){
   auto t=record(d,1);
   lab[t[a]*B+t[b]]=H.get(q);
  }
  std::vector<U> slices(1<<rc);
  for(unsigned s=1;s<slices.size();s++){unsigned j=__builtin_ctz(s);slices[s]=slices[s^(1u<<j)]^T[j];}
  std::vector<std::vector<unsigned>> adj(n);
  std::vector<bool> built(n);
  auto adjacency=[&](unsigned i)->const std::vector<unsigned>&{
   if(built[i])return adj[i];built[i]=true;
   auto& F=adj[i];
   if(!factor_adjacency){
    for(unsigned j=1;j<n;j++)if(j!=i && H.get(Q[i]^Q[j]))F.push_back(j);
    return F;
   }
   auto emit=[&](unsigned a,unsigned b,unsigned c,unsigned d){
    unsigned x=lab[a*B+b],y=lab[c*B+d];
    if(!x||!y)return;
    if(x==i||y==i||x==y||(Q[x]^Q[y]^Q[i]))std::abort();
    F.push_back(x);F.push_back(y);
   };
   for(U S:slices){
    Fact g=factor(G[i][0]^S);
    if(!g.n)std::abort();
    if(g.n==1){
     const unsigned x=g.x[0],y=g.y[0];
     for(unsigned h=1;h<A;h++)if(h<(h^x))emit(h,y,h^x,y);
     for(unsigned h=1;h<B;h++)if(h<(h^y))emit(x,h,x,h^y);
    }else if(g.n==2){
     const unsigned x=g.x[0],y=g.y[0],u=g.x[1],v=g.y[1];
     emit(x,y,u,v);emit(x,y^v,x^u,v);emit(u,y^v,x^u,y);
    }
   }
   std::sort(F.begin(),F.end());F.erase(std::unique(F.begin(),F.end()),F.end());
   return F;
  };
  uint64_t outside_probes=0;
  for(unsigned h:heavy)for(unsigned i:adjacency(h)){
   unsigned j=H.get(Q[h]^Q[i]);if(j<=i)continue;
   ++lines;
   if((really_heavy[i]&&i<h)||(really_heavy[j]&&j<h))continue;
   U x=Q[h],y=Q[i],z=Q[j];
   Row rr;unsigned base=0;for(unsigned b:{0u,h,i,j})for(U q:G[b])if(rr.put(q,0))++base;
   if(base+4*maxweight<want)continue;
   std::unordered_set<U,UHash> outside;
   // If four novel-free buckets cannot supply enough dimensions, an
   // exterior productive must be present in any candidate. That vertex
   // has a neighbor along this line (there are >=2 active exterior
   // points), so it can also serve as the outside-coset representative.
   const bool require_external_productive=base+4<want;
   for(unsigned t:{h,i,j})for(unsigned f:adjacency(t)){
    if(require_external_productive&&!novel[f])continue;
    U w=Q[f];
    if(w==x||w==y||w==z)continue;
    auto q=std::array<U,4>{w,w^x,w^y,w^z};
    if(!outside.insert(*std::min_element(q.begin(),q.end())).second)continue;
    ++outside_probes;
    std::array<unsigned,7> V{h,i,j,f,H.get(w^x),H.get(w^y),H.get(w^z)};
    unsigned count=0,extra=0;bool ok=true;
    for(unsigned t=3;t<7;t++)if(V[t]){
     ++count;extra+=1+novel[V[t]];
     if(really_heavy[V[t]]&&V[t]<h)ok=false;
     unsigned s=H.get(Q[V[t]]^x);
     if(s>V[t]&&V[t]<i)ok=false;
    }
    if(!ok||count<2||base+extra<want)continue;
    add(x,y,w,true);
   }
  }
  std::cerr<<"productive lines "<<lines<<" outside cosets "<<outside_probes<<"\n";
 // At most four occupied points: because zc<=3, at least one is heavy.
 // Two heavy points can serve as independent anchors; with exactly one
 // heavy, it must itself have enough weight for feasibility.
 if(zc+4>=want && !has_ambient)std::abort();
 unsigned mx=0;
 for(unsigned i=1;i<n;i++)mx=std::max(mx,L[i]);
 std::vector<std::vector<unsigned>> eligible(mx+1);
 for(unsigned lev=1;lev<=mx;lev++)for(unsigned k=1;k<n;k++)if(L[k]>=lev)eligible[lev].push_back(k);
 if(has_ambient){
  std::vector<unsigned> h;
  for(unsigned i=1;i<n;i++)if(really_heavy[i])h.push_back(i);
  for(unsigned i=0;i<h.size();i++)for(unsigned j=i+1;j<h.size();j++)
   for(unsigned k=j+1;k<h.size();k++){
    U u=Q[h[i]],v=Q[h[j]],w=Q[h[k]];
    if(H.get(u^v)||H.get(u^w)||H.get(v^w)||!H.get(u^v^w))continue;
    add(u,v,w,false);
   }
 }else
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
