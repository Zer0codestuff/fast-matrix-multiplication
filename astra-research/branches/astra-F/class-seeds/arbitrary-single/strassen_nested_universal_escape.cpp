// Relax each inner Strassen pairspan to any 7-space with no rank-one factor collisions.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <map>
using U=uint16_t;
using Mask=std::array<U,7>;
struct Col{std::array<unsigned,4> v{};};
struct Point{Col a,b;Mask q;};
std::array<unsigned,7>A,B;
std::array<int,65536>memory;
std::array<unsigned,65536>lab;
using Row=std::array<U,16>;
std::array<Row,256>g;
std::array<std::array<int,256>,256>d;
U mat(unsigned a,unsigned b){U z=0;for(int i=0;i<4;i++)if(a>>i&1)z|=b<<(4*i);return z;}
unsigned id(const Col&a){unsigned q=0;for(int i=0;i<4;i++)q|=a.v[i]<<(4*i);return q;}
Col col(unsigned x){Col a;for(auto&j:a.v){j=x&15;x>>=4;}return a;}
unsigned rk(const Col&a){std::array<unsigned,4>q{};unsigned n=0;for(auto j:a.v){while(j){auto k=31-__builtin_clz(j);if(!q[k]){q[k]=j;n++;break;}j^=q[k];}}return n;}
unsigned rankPop(unsigned x){return __builtin_popcount(x);}
std::vector<Col> planes(){std::vector<Col>p;for(unsigned a=1;a<16;a++)p.push_back(Col{{a,0,0,0}});
 for(unsigned a=1;a<16;a++)for(unsigned b=a+1;b<16;b++)if((a^b)>b)p.push_back(Col{{a,b,0,0}});
 if(p.size()!=50)std::abort();return p;}
Mask projection(Col u,Col v,Col a,Col b){Mask V{};for(unsigned r=0;r<4;r++)for(unsigned s=0;s<4;s++){
 int q=d[u.v[r]+16*a.v[r]][v.v[s]+16*b.v[s]];if(q<0)std::abort();for(unsigned k=0;k<7;k++)if(q>>k&1)V[k]|=1<<(4*r+s);
}return V;}
bool single(const std::vector<U>&a){std::vector<unsigned>v;for(auto q:a)if(lab[q])v.push_back(lab[q]);
 for(unsigned i=0;i<v.size();i++)for(unsigned j=0;j<i;j++)if(v[i]!=v[j]&&(((v[i]^v[j])&15)==0||((v[i]^v[j])>>4)==0))return false;
 return true;}
bool pair(const Mask&p,const Mask&q){for(unsigned i=0;i<7;i++)if(!single({p[i],q[i],U(p[i]^q[i])}))return false;return true;}
bool triple(const Mask&p,const Mask&q,const Mask&r){for(unsigned i=0;i<7;i++)if(!single({p[i],q[i],r[i],U(p[i]^q[i]),U(p[i]^r[i]),U(q[i]^r[i]),U(p[i]^q[i]^r[i])}))return false;return true;}
struct BinarySpace{
 std::array<unsigned,16> b{};unsigned r=0;
 void add(unsigned x){while(x){unsigned i=31-__builtin_clz(x);if(!b[i]){b[i]=x;r++;return;}x^=b[i];}}
};
// Selecting k=4 exterior points: their three differences form the coefficient domain.
// Rank-one-generated leaf spans constrain the affected native slots exactly.
// Test an omission of five using all simultaneous spans and output outer independence.
std::pair<unsigned,bool> eligible(const std::array<Mask,3>&V,const std::array<unsigned,7>&F,const std::array<unsigned,8>&rankneeded){
 std::array<BinarySpace,7>E;std::array<unsigned,7>cap{};unsigned UC=0,gg=0;
 for(unsigned i=0;i<7;i++){
  BinarySpace S,P;
  for(unsigned k=1;k<8;k++){
    U q=0;for(unsigned l=0;l<3;l++)if(k>>l&1)q^=V[l][i];S.add(q);if(lab[q])P.add(q);
  }
  for(unsigned k=0;k<16;k++)E[i].add(((V[0][i]>>k)&1)|(((V[1][i]>>k)&1)<<1)|(((V[2][i]>>k)&1)<<2));
  if(E[i].r!=S.r)std::abort();
  gg+=S.r==P.r;
  // The number of old output factors in this leaf that a subspace can contain.
  for(unsigned j=0;j<8;j++)if(rankneeded[j]<=E[i].r)cap[i]=j;
  if(S.r==P.r)cap[i]=std::min(cap[i],S.r);
  UC+=cap[i];
 }
 if(UC<5)return {gg,false};
 std::array<unsigned,128>rankE,rankF,di{};
 rankE[0]=rankF[0]=0;
 for(unsigned z=1;z<128;z++){
  BinarySpace U,W;for(unsigned i=0;i<7;i++)if(z>>i&1){for(unsigned x:E[i].b)U.add(x);W.add(F[i]);}
  rankE[z]=U.r;rankF[z]=W.r;
 }
 auto subsets=[&](){
  for(unsigned t=1;t<128;t++){
   if(rankF[t]!=rankPop(t))continue;
   unsigned sum=0;for(unsigned j=0;j<7;j++)if(t>>j&1)sum+=di[j];
   if(sum>rankE[t])return false;
  }
  return true;
 };
 auto dfs=[&](auto &self,unsigned j,unsigned left)->bool{
  if(!left)return subsets();if(j==7)return false;
  for(unsigned k=0;k<=std::min(cap[j],left);k++){
    di[j]=rankneeded[k];if(self(self,j+1,left-k))return true;di[j]=0;
  }
  return false;
 };
 return {gg,dfs(dfs,0,5)};
}
using Native=std::array<std::vector<U>,7>;
struct Tri{bool good{};Native N;std::array<std::vector<unsigned>,3>P;};
Tri analyze(const std::array<Mask,3>&V){
 Tri R;R.good=true;
 for(unsigned i=0;i<7;i++){
  std::set<U>X;for(unsigned l=1;l<8;l++){
   U p=0;for(unsigned j=0;j<3;j++)if(l>>j&1)p^=V[j][i];if(lab[p])X.insert(p);
  }
  R.N[i]=std::vector<U>(X.begin(),X.end());
  BinarySpace W;for(auto u:X)W.add(u);
  if(W.r!=X.size()||!single(R.N[i])){R.good=false;return R;}
  for(unsigned j=0;j<3;j++){
   unsigned z=0;bool got=false;
   for(unsigned l=0;l<(1u<<W.r);l++){
     U f=0;for(unsigned k=0;k<W.r;k++)if(l>>k&1)f^=R.N[i][k];
     if(f==V[j][i]){z=l;got=true;break;}
   }
   if(!got){R.good=false;return R;}
   for(unsigned r=0;r<W.r;r++)if(z>>r&1)R.P[j].push_back((i<<16)+R.N[i][r]);
  }
 }
 return R;
}
bool merge(Native&b,const Native&a){
 for(unsigned i=0;i<7;i++){
  for(U x:a[i])if(std::find(b[i].begin(),b[i].end(),x)==b[i].end())b[i].push_back(x);
  if(b[i].size()>7||!single(b[i]))return false;
  BinarySpace R;for(U x:b[i])R.add(x);if(R.r!=b[i].size())return false;
 }
 return true;
}
struct Ext{unsigned id;Native N;std::vector<unsigned> P;};
using Big=__uint128_t;
static unsigned dominant=0;
std::uint64_t dominant_nodes=0,dominant_good=0;std::map<std::pair<unsigned,unsigned>,std::uint64_t> dominant_hist;
unsigned inflated(const std::map<unsigned,Big>&R){
 std::map<Big,unsigned> C;for(auto [k,v]:R)if(v)++C[v];unsigned a=(1u<<dominant);unsigned p=a-1;for(auto [v,k]:C)p+=std::min(k,a);return p;
}

std::uint64_t nodes=0,rich=0,four=0;unsigned maxsize=0;std::map<int,std::uint64_t>gaps,fourgaps;
std::map<unsigned,std::uint64_t>five_caps;std::map<std::vector<unsigned>,std::uint64_t>five_shapes;
void higher(unsigned i,unsigned j,unsigned k,const std::vector<Point>&Q,const std::vector<std::set<unsigned>>&e,unsigned u0,unsigned v0){
 // The seed triangle contains indices i>j>k, representative exterior P has implicit zero incidence row.
 auto T=analyze({Q[k].q,Q[j].q,Q[i].q});if(!T.good)std::abort();
 std::vector<Ext>L;
 for(unsigned z=i+1;z<Q.size();z++){
  if(!e[z].count(i)||!e[z].count(j)||!e[z].count(k))continue;
  auto w=analyze({Q[k].q,Q[j].q,Q[z].q});if(!w.good)continue;
  Native M=T.N;if(!merge(M,w.N))continue;
  if(w.P[0]!=T.P[0]||w.P[1]!=T.P[1])std::abort();
  L.push_back(Ext{z,w.N,w.P[2]});
 }
 std::vector<unsigned> ids{k,j,i};std::map<unsigned,Big> R;
 for(unsigned a=0;a<3;a++)for(auto j0:T.P[a])R[j0]|=Big(1)<<a;
 {std::set<Big> V;for(auto [k,v]:R)if(v)V.insert(v);fourgaps[int(V.size())-4]++;four+=V.size()>4;}
 if(dominant){unsigned cap=inflated(R);++dominant_hist[{4,cap}];dominant_good+=cap>=4+dominant+2;}
 if(L.empty())return;
 for(const auto&A:L){
  auto X=R;for(unsigned r:A.P)X[r]|=Big(1)<<3;
  std::map<unsigned,unsigned>cc;for(auto [k,v]:X)if(v)++cc[unsigned(v)];
  unsigned cap=1;std::vector<unsigned>P;for(auto [k,v]:cc){cap+=std::min(v,2u);P.push_back(v);}std::sort(P.begin(),P.end());
  ++five_caps[cap];++five_shapes[P];
 }
 auto dfs=[&](auto &self,const Native&N,const std::map<unsigned,Big>&R,std::vector<const Ext*>W)->void{
  ++nodes;maxsize=std::max(maxsize,unsigned(ids.size()+1));
  const unsigned length=ids.size()+1;
  if(dominant){
   ++dominant_nodes;
   if(length>4){unsigned cap=inflated(R);++dominant_hist[{length,cap}];dominant_good+=cap>=length+dominant+2;}
  }
  std::set<Big>cur;for(auto [k,v]:R)if(v)cur.insert(v);
  if(length>=5){
   int gap=int(cur.size())-int(length);++gaps[gap];
   if(gap>0){++rich;if(rich<=20){std::cout<<"rich "<<u0<<' '<<v0<<' '<<length<<' '<<cur.size();for(unsigned x:ids)std::cout<<' '<<id(Q[x].a)<<' '<<id(Q[x].b);std::cout<<'\n';}}
  }
  if(W.empty())return;
  // Each eventual distinct selected incidence is a restriction of a full row.
  auto D=R;
  for(unsigned z=0;z<W.size();z++)for(unsigned x:W[z]->P)D[x]|=Big(1)<<(ids.size()+z);
  std::set<Big>U;for(auto [k,v]:D)if(v)U.insert(v);
  if(!dominant&&U.size()<=length+1)return;
  if(dominant&&inflated(D)<=length+dominant+2)return;
  for(unsigned w=0;w<W.size();w++){
   auto a=W[w];Native NX=N;if(!merge(NX,a->N))continue;
   auto R0=R;for(unsigned j0:a->P)R0[j0]|=Big(1)<<ids.size();
   std::vector<const Ext*> B;
   for(unsigned q=w+1;q<W.size();q++){
    auto t=W[q];auto NA=NX;
    if(e[t->id].count(a->id)&&merge(NA,t->N))B.push_back(t);
   }
   ids.push_back(a->id);self(self,NX,R0,B);ids.pop_back();
  }
 };
 std::vector<const Ext*>O;for(const auto&x:L)O.push_back(&x);dfs(dfs,T.N,R,O);
}
std::uint64_t four7_basic=0,four7_outer=0,four7_inner=0,four7_both=0;
std::uint64_t r2_four=0;
std::map<std::vector<unsigned>,std::uint64_t> row_shapes;std::uint64_t starframes=0;std::array<std::uint64_t,4> star_g{};
void quota2star(const std::array<Mask,3>&V,const std::array<unsigned,7>&F){
 const auto Q=analyze(V);if(!Q.good)std::abort();
 std::map<unsigned,unsigned> rows;for(unsigned i=0;i<3;i++)for(unsigned u:Q.P[i])rows[u]|=1<<i;
 std::map<unsigned,std::vector<unsigned>> data;BinarySpace R;for(auto [v,k]:rows){data[k].push_back(v>>16);R.add(k);}
 std::vector<unsigned> sizes;for(auto &x:data)sizes.push_back(x.second.size());std::sort(sizes.begin(),sizes.end());++row_shapes[sizes];
 if(data.size()!=3||R.r!=3||sizes[0]<2)return;
 std::array<std::vector<unsigned>,3> G;unsigned jj=0;for(auto &x:data)G[jj++]=x.second;
 bool has=false;std::array<bool,4> found{};
 for(unsigned z=0;z<7;z++){
  if(Q.N[z].size()==7)continue; // the central omitted dyad has prefix zero
  std::array<std::set<unsigned>,3>option;
  for(unsigned i=0;i<3;i++)for(unsigned j=0;j<G[i].size();j++)for(unsigned k=0;k<j;k++){
    const unsigned a=G[i][j],b=G[i][k];
    if(a==z&&b==z)option[i].insert(0);
    if(a!=b&&(F[a]^F[b])==F[z])option[i].insert((1<<a)|(1<<b));
  }
  for(auto a:option[0])for(auto b:option[1])for(auto c:option[2])if(!(a&b)&&!(a&c)&&!(b&c)){
    unsigned num=(a==0)+(b==0)+(c==0);if(num<3){found[num]=true;has=true;}
  }
 }
 if(has){++starframes;for(unsigned i=0;i<4;i++)star_g[i]+=found[i];}
}
std::set<std::array<unsigned,7>> pair_incidence_profiles;
std::set<std::array<unsigned,7>> ranktwo_pair_incidence_profiles;std::uint64_t ranktwo_profile_frames=0;
std::map<std::vector<unsigned>,std::uint64_t> pair_shapes;std::map<unsigned,std::uint64_t> pair_ungenerated;std::map<std::vector<unsigned>,std::uint64_t> pair_leaf_shapes;
void pairprofile(const Mask&P,const Mask&Q,bool ranktwo){
 const std::array<Mask,3>V={P,Q,Mask{}};const auto W=analyze(V);
 unsigned bad=0;
 for(unsigned i=0;i<7;i++) {
  BinarySpace S,X;for(U u:{P[i],Q[i],U(P[i]^Q[i])}){S.add(u);if(lab[u])X.add(u);}
  bad+=S.r>X.r;
 }
 ++pair_ungenerated[bad];
 if(!W.good)return;
 std::map<unsigned,unsigned> rows;for(unsigned i=0;i<2;i++)for(unsigned u:W.P[i])rows[u]|=1<<i;
 std::array<std::vector<unsigned>,4> by;
 for(auto [v,k]:rows)by[k].push_back(v>>16);
 std::vector<unsigned>sizes;
 for(unsigned i=1;i<=3;i++)sizes.push_back(by[i].size());std::sort(sizes.begin(),sizes.end());++pair_shapes[sizes];
 std::vector<unsigned>ss(7);for(unsigned i=1;i<=3;i++)for(unsigned x:by[i])++ss[x];std::sort(ss.begin(),ss.end());++pair_leaf_shapes[ss];
 std::array<unsigned,3> perm{1,2,3};std::array<unsigned,7> best;best.fill(64);
 do{std::array<unsigned,7> U{};for(unsigned i=1;i<=3;i++)for(unsigned x:by[i])U[x]+=unsigned(1)<<(2*(perm[i-1]-1));best=std::min(best,U);}while(std::next_permutation(perm.begin(),perm.end()));
 pair_incidence_profiles.insert(best);if(ranktwo){ranktwo_pair_incidence_profiles.insert(best);++ranktwo_profile_frames;}

}
std::array<std::vector<std::pair<unsigned,unsigned>>,7>selectors;
std::uint64_t check32_all=0,check32_active=0,check32_out=0,check32_possible=0;unsigned check32_hard=0;
bool survive(const Col&a,const Col&b,unsigned x,unsigned y){bool g=false,h=false;
 for(unsigned v:a.v)g|=(__builtin_popcount(v&x)&1);for(unsigned v:b.v)h|=(__builtin_popcount(v&y)&1);return g&&h;}
void check32(const Col&a,const Col&b,const Point&Q,const Point&R,const std::array<unsigned,7>&Fout){
 // The three-point coset for the other classes is outside relaxed W*.
 // The fourth direction's outside output pattern must differ on two leaves on a line through the exceptional leaf e.
 std::array<U,7> allowed{};std::array<bool,7> bad{},hard{};
 for(unsigned j=0;j<7;j++){
  const U p=Q.q[j],q=R.q[j],r=p^q;
  if(!single({p,q,r})){bad[j]=true;continue;}
  BinarySpace S,X;S.add(p);S.add(q);X.add(lab[p]?p:0);X.add(lab[q]?q:0);X.add(lab[r]?r:0);
  if(!S.r)continue;
  if(S.r>X.r){
    hard[j]=true;
    if(S.r==2)allowed[j]=14;else allowed[j]=1<<((p!=0)+2*(q!=0));
    continue;
  }
  // Expand difference matrices in the independent native rank-one basis.
  const auto V=analyze({Mask{p,0,0,0,0,0,0},Mask{q,0,0,0,0,0,0},Mask{}});
  if(!V.good){bad[j]=true;continue;}
  std::map<unsigned,unsigned> rows;for(unsigned i=0;i<2;i++)for(unsigned u:V.P[i])rows[u]|=1<<i;
  for(auto [u,v]:rows)allowed[j]|=1<<v;
 }
 for(unsigned e=0;e<7;e++){
   if(!(Q.q[e]||R.q[e]))continue;
   bool ok=true;for(unsigned j=0;j<7;j++)if(j!=e&&bad[j])ok=false;
   if(!ok)continue;
   ++check32_all;
   bool found=false;for(auto [x,y]:selectors[e])if(!survive(a,b,x,y)||!survive(Q.a,Q.b,x,y)||!survive(R.a,R.b,x,y)){found=true;break;}
   if(found)continue;
   ++check32_active;
   for(unsigned j=0;j<7;j++)if(j!=e)for(unsigned k=0;k<j;k++)if(k!=e&&(Fout[j]^Fout[k])==Fout[e]&&allowed[j]&&allowed[k]&&__builtin_popcount(allowed[j]|allowed[k])>=2){
     found=true;check32_hard+=hard[j]||hard[k];++check32_possible;
     if(check32_possible<=40){std::cout<<"check32 "<<e<<' '<<j<<' '<<k<<' '<<id(a)<<' '<<id(b)<<' '<<id(Q.a)<<' '<<id(Q.b)<<' '<<id(R.a)<<' '<<id(R.b)<<' '<<allowed[j]<<' '<<allowed[k]<<'\n';}
   }
   if(found) ++check32_out;
 }
}
std::array<std::set<std::array<unsigned,7>>,7> balanced_native_profiles;
std::uint64_t balanced_native_quads=0,balanced_native_slots=0,balanced_native_shape=0,balanced_native_ambiguous=0;
void balanced_native(const std::vector<Point>&Q){
 // This is the relaxed coset of the four points in the two classes *not* in W*.
 // Differences that cross those two classes are allowed one exceptional outer leaf.
 const unsigned n=Q.size();if(n<3)return;
 std::vector<std::vector<unsigned>> bad(n,std::vector<unsigned>(n));
 for(unsigned a=0;a<n;a++)for(unsigned b=0;b<a;b++){
   unsigned z=0;for(unsigned i=0;i<7;i++){
    const U x=Q[a].q[i],y=Q[b].q[i];if(!single({x,y,U(x^y)}))z|=1<<i;
   }bad[a][b]=z;
 }
 for(unsigned a=0;a<n;a++)for(unsigned b=0;b<a;b++)for(unsigned c=0;c<b;c++){
  unsigned err=bad[a][b]|bad[a][c]|bad[b][c];if(__builtin_popcount(err)>1)continue;
  const std::array<Mask,3>V{Q[a].q,Q[b].q,Q[c].q};
  std::array<std::vector<unsigned>,7>labels;unsigned unknown=0;
  for(unsigned i=0;i<7;i++)if(!(err>>i&1)){
    const std::vector<U> v={V[0][i],V[1][i],V[2][i],U(V[0][i]^V[1][i]),U(V[0][i]^V[2][i]),U(V[1][i]^V[2][i]),U(V[0][i]^V[1][i]^V[2][i])};
    if(!single(v)){err|=1<<i;if(__builtin_popcount(err)>1)break;continue;}
    std::array<Mask,3> X{};for(unsigned j=0;j<3;j++)X[j][0]=V[j][i];const auto S=analyze(X);
    if(!S.good){unknown|=1<<i;continue;}
    std::map<unsigned,unsigned> rows;for(unsigned j=0;j<3;j++)for(unsigned w:S.P[j])rows[w]|=1<<j;
    for(auto [u,w]:rows)labels[i].push_back(w);
  }
  if(__builtin_popcount(err)>1)continue;
  ++balanced_native_quads;
  for(unsigned e=0;e<7;e++)if(!err||err==(1u<<e)){
    for(unsigned m=0;m<3;m++){
      const unsigned u=(m+1)%3,v=(m+2)%3;
      if(!V[u][e]||!V[v][e])continue;
      // All within-class differences have actual rank two (F75).
      const std::array<unsigned,3>I{a,b,c};
      const auto &Pm=Q[I[m]],&Pu=Q[I[u]],&Pv=Q[I[v]];
      if(!rankPop(id(Pm.a))||!rankPop(id(Pm.b)))std::abort();
      // P is supplied separately to the caller's filtering below; comparison among the other pair suffices as relaxation.
      if(Pu.a.v==Pv.a.v||Pu.b.v==Pv.b.v)continue;
      ++balanced_native_slots;
      std::array<unsigned,7>K{};unsigned total=0;
      for(unsigned j=0;j<7;j++)if(j!=e){
        if(unknown>>j&1){K[j]=0xffffffffu;total+=7;continue;}
        for(unsigned w:labels[j]){
          unsigned r=((w>>m)&1)|(((w>>u)&1)<<1)|((((w>>u)^(w>>v))&1)<<2);
          if(!r)std::abort();K[j]+=1<<(3*(r-1));++total;
        }
      }
      if(total<2)continue;
      ++balanced_native_shape;balanced_native_ambiguous+=bool(unknown&~(1u<<e));
      balanced_native_profiles[e].insert(K);
    }
  }
 }
}
void four_k7(const std::array<Mask,3>&V,const std::array<unsigned,7>&F){
 // Necessary rank-one output compatibility for the only remaining (1,2,2) prefix profile.
 const auto Q=analyze(V);if(!Q.good)std::abort();
 std::map<unsigned,unsigned> rows;for(unsigned i=0;i<3;i++)for(unsigned u:Q.P[i])rows[u]|=1<<i;
 std::map<unsigned,std::vector<unsigned>> data;for(auto [v,k]:rows)data[k].push_back(v>>16);
 if(data.size()!=3)return;
 std::vector<std::vector<unsigned>>c;for(auto &r:data)c.push_back(r.second);
 std::sort(c.begin(),c.end(),[](auto&a,auto&b){return a.size()<b.size();});
 if(c[0].size()!=1||c[1].size()!=2||c[2].size()!=2)return;
 ++four7_basic;bool out=false,in=false;
 // A two-dimensional kernel all of whose nonzero directions are native rank one.
 // It has either fixed outer factor (one exceptional leaf) or fixed inner factor (three outer leaves on a line).
 for(unsigned e=0;e<7;e++){
    if(Q.N[e].size()>4)continue; // three distinct zero-prefix old axes there
    bool ok=true;for(unsigned j=1;j<=2;j++){
      auto U=c[j];if(U[0]==U[1])ok&=(U[0]==e);else ok&=(F[U[0]]^F[U[1]])==F[e];
    }
    if(ok)out=true;
 }
 for(unsigned a=0;a<7;a++)for(unsigned b=a+1;b<7;b++)for(unsigned d=b+1;d<7;d++)if(!(F[a]^F[b]^F[d])){
    unsigned line=(1<<a)|(1<<b)|(1<<d);
    if(Q.N[a].size()>=7||Q.N[b].size()>=7||Q.N[d].size()>=7)continue;
    bool ok=true;unsigned seen=0;
    for(unsigned j=1;j<=2;j++){
      auto U=c[j];if(U[0]==U[1])ok&=bool(line>>U[0]&1);else {
         const unsigned mask=(1<<U[0])|(1<<U[1]);
         if((mask&line)||(mask&seen)){ok=false;break;}
         seen|=mask;ok&=(F[a]==(F[U[0]]^F[U[1]])||F[b]==(F[U[0]]^F[U[1]])||F[d]==(F[U[0]]^F[U[1]]));
      }
    }
    if(ok)in=true;
 }
 four7_outer+=out;four7_inner+=in;four7_both+=out&&in;
}
void print(unsigned i,unsigned j,unsigned k, const std::vector<Point>&Q){std::cout<<' '<<id(Q[i].a)<<' '<<id(Q[i].b)<<' '<<id(Q[j].a)<<' '<<id(Q[j].b)<<' '<<id(Q[k].a)<<' '<<id(Q[k].b);}
int main(int argc,char**argv){
 const bool five_only=argc==2&&std::string(argv[1])=="five";
 dominant=(argc==2&&std::string(argv[1])=="dominant")?1:(argc==2&&std::string(argv[1])=="dominant2")?2:0;for(unsigned i=0;i<7;i++)if(!(std::cin>>A[i]>>B[i]))return 1;
 std::array<unsigned,7> Fout;for(auto&f:Fout)if(!(std::cin>>f))return 3;
 std::array<unsigned,8> rankneeded;rankneeded.fill(9);for(unsigned m=0;m<128;m++){BinarySpace S;for(unsigned i=0;i<7;i++)if(m>>i&1)S.add(Fout[i]);rankneeded[rankPop(m)]=std::min(rankneeded[rankPop(m)],S.r);}
 memory.fill(-1);for(unsigned n=0;n<128;n++){U q=0;for(unsigned i=0;i<7;i++)if(n>>i&1)q^=mat(A[i],B[i]);if(memory[q]>=0)return 2;memory[q]=n;}
 for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++)lab[mat(a,b)]=a+16*b;
 for(unsigned a=0;a<256;a++)for(unsigned b=0;b<256;b++){
  const int p=memory[mat(a&15,b&15)^mat(a>>4,b>>4)];d[a][b]=p;if(p>=0)g[a][b&15]|=1<<(b>>4);
 }
 for(unsigned x=1;x<16;x++)for(unsigned y=1;y<16;y++){
  unsigned u=0;for(unsigned i=0;i<7;i++)if((__builtin_popcount(x&A[i])&1)&&(__builtin_popcount(y&B[i])&1))u|=1<<i;
  if(u&&!(u&(u-1)))selectors[__builtin_ctz(u)].emplace_back(x,y);
 }
 std::map<unsigned,std::uint64_t>hist,triples;std::uint64_t total=0,feasible=0;std::map<unsigned,std::uint64_t> allgen,somegen;
 const auto F=planes();std::vector<Col>C;for(unsigned u=1;u<65536;u++){auto v=col(u);if(rk(v)<=2)C.push_back(v);}
 std::cerr<<"canonical "<<F.size()<<" possible neighbors "<<C.size()<<'\n';
 for(const auto&u:F){
  std::array<std::vector<Point>,50>G;
  for(const auto&a:C){
   if(id(a)==id(u))continue;
   Row U0;U0.fill(65535);for(int i=0;i<4;i++)for(unsigned j=0;j<16;j++)U0[j]&=g[u.v[i]+16*a.v[i]][j];
   U mask=0;for(unsigned j=0;j<16;j++)if(U0[j])mask|=1<<j;if(mask<=1)continue;
   for(unsigned jj=0;jj<F.size();jj++){
    const auto&v=F[jj];if(!(mask>>v.v[0]&1)||!(mask>>v.v[1]&1))continue;
    if(v.v[1]==0&&u.v[1]==0&&memory[mat(u.v[0],v.v[0])]>=0)continue; // P in relaxed W0 tensor full inner space
    Row q;for(unsigned i=0;i<4;i++)q[i]=U0[v.v[i]];
    for(U i=q[0];i;i&=i-1)for(U j=q[1];j;j&=j-1)for(U k=q[2];k;k&=k-1)for(U l=q[3];l;l&=l-1){
     Col b{{unsigned(__builtin_ctz(i)),unsigned(__builtin_ctz(j)),unsigned(__builtin_ctz(k)),unsigned(__builtin_ctz(l))}};
     if(!id(b)||id(b)==id(v)||rk(b)>2)continue;
     G[jj].push_back({a,b,projection(u,v,a,b)});
    }
   }
  }
  for(unsigned w=0;w<F.size();w++){
   auto v=F[w];auto&Q=G[w];if(v.v[1]==0&&u.v[1]==0&&memory[mat(u.v[0],v.v[0])]>=0)continue;
   if(!u.v[1])for(unsigned i=0;i<7;i++)if(u.v[0]==A[i])for(unsigned r=1;r<16;r++){
    Col v1=v;for(unsigned k=0;k<4;k++)if(r>>k&1)v1.v[k]^=B[i];
    if(id(v1)&&rk(v1)<=2)Q.push_back({u,v1,projection(u,v,u,v1)});
   }
   if(!v.v[1])for(unsigned i=0;i<7;i++)if(v.v[0]==B[i])for(unsigned r=1;r<16;r++){
    Col u1=u;for(unsigned k=0;k<4;k++)if(r>>k&1)u1.v[k]^=A[i];
    if(id(u1)&&rk(u1)<=2)Q.push_back({u1,v,projection(u,v,u1,v)});
   }
   ++hist[Q.size()];std::uint64_t n=0;
   std::vector<std::vector<unsigned>>H(Q.size());std::vector<std::set<unsigned>>e(Q.size());
   for(unsigned i=0;i<Q.size();i++)for(unsigned j=0;j<i;j++){if(pair(Q[i].q,Q[j].q)){H[i].push_back(j);e[i].insert(j);if(argc>3)pairprofile(Q[i].q,Q[j].q,Q[i].a.v!=Q[j].a.v&&Q[i].b.v!=Q[j].b.v&&Q[i].a.v!=u.v&&Q[i].b.v!=v.v&&Q[j].a.v!=u.v&&Q[j].b.v!=v.v);}if(argc>4)check32(u,v,Q[i],Q[j],Fout);}
   for(unsigned i=0;i<Q.size();i++)for(auto j:H[i])for(auto k:H[j])if(e[i].count(k)&&triple(Q[i].q,Q[j].q,Q[k].q)){
    ++n;++total;
    if(argc>3){
      std::set<unsigned> A0{id(u),id(Q[i].a),id(Q[j].a),id(Q[k].a)},B0{id(v),id(Q[i].b),id(Q[j].b),id(Q[k].b)};
      if(A0.size()==4&&B0.size()==4)++r2_four;
    }
    const auto [gg,ok]=eligible({Q[i].q,Q[j].q,Q[k].q},Fout,rankneeded);++allgen[gg];
    if(ok){++somegen[gg];++feasible;}
    if(argc>1)higher(i,j,k,Q,e,id(u),id(v));
    if(argc>2)quota2star({Q[i].q,Q[j].q,Q[k].q},Fout);
    if(five_only)four_k7({Q[i].q,Q[j].q,Q[k].q},Fout);
    if(n<=3){std::cout<<"example "<<id(u)<<' '<<id(v);print(i,j,k,Q);std::cout<<'\n';}
   }
   if(argc>5)balanced_native(Q);
   if(n){++triples[n];std::cout<<"frame "<<id(u)<<' '<<id(v)<<' '<<Q.size()<<' '<<n<<'\n';}
  }
 }
 std::cerr<<"neighbors";for(auto x:hist)std::cerr<<' '<<x.first<<':'<<x.second;std::cerr<<"\ntriangles "<<total;
 for(auto x:triples)std::cerr<<' '<<x.first<<':'<<x.second;std::cerr<<'\n';
 std::cerr<<"four "<<four;for(auto x:fourgaps)std::cerr<<' '<<x.first<<':'<<x.second;std::cerr<<'\n';
 std::cerr<<"higher "<<nodes<<" maxsize "<<maxsize<<" rich "<<rich;for(auto x:gaps)std::cerr<<' '<<x.first<<':'<<x.second;std::cerr<<'\n';
 if(argc>2){std::cerr<<"starframes "<<starframes;for(auto z:star_g)std::cerr<<' '<<z;std::cerr<<" profiles";for(auto [K,z]:row_shapes){std::cerr<<' ';for(unsigned x:K)std::cerr<<x<<',';std::cerr<<':'<<z;}std::cerr<<'\n';}
 if(argc>3){std::cerr<<"pair ungenerated";for(auto [k,v]:pair_ungenerated)std::cerr<<' '<<k<<':'<<v;std::cerr<<" output";for(auto [K,z]:pair_shapes){std::cerr<<' ';for(unsigned x:K)std::cerr<<x<<',';std::cerr<<':'<<z;}std::cerr<<" leaf";for(auto [K,z]:pair_leaf_shapes){std::cerr<<' ';for(unsigned x:K)std::cerr<<x<<',';std::cerr<<':'<<z;}std::cerr<<'\n';}
 if(argc>3){std::cerr<<"ranktwo profiles "<<ranktwo_profile_frames<<' '<<ranktwo_pair_incidence_profiles.size()<<" quartets "<<r2_four<<'\n';for(auto x:ranktwo_pair_incidence_profiles){std::cout<<"ranktwo-pairprofile";for(auto u:x)std::cout<<' '<<u;std::cout<<'\n';}}
 if(argc>3){for(auto x:pair_incidence_profiles){std::cout<<"pairprofile";for(auto u:x)std::cout<<' '<<u;std::cout<<'\n';}}
 if(argc>4)std::cerr<<"check32 "<<check32_all<<' '<<check32_active<<' '<<check32_out<<' '<<check32_possible<<" hard "<<check32_hard<<'\n';
 if(argc>5){std::cerr<<"balanced-native "<<balanced_native_quads<<' '<<balanced_native_slots<<' '<<balanced_native_shape<<' '<<balanced_native_ambiguous;
  for(unsigned e=0;e<7;e++){
    std::cerr<<' '<<balanced_native_profiles[e].size();
    for(auto K:balanced_native_profiles[e]){std::cout<<"balanced-native-profile "<<e;for(unsigned z:K)std::cout<<' '<<z;std::cout<<'\n';}
  }std::cerr<<'\n';}
 if(dominant){std::cerr<<"dominant "<<dominant_nodes<<' '<<dominant_good;for(auto [p,c]:dominant_hist)std::cerr<<' '<<p.first<<','<<p.second<<':'<<c;std::cerr<<'\n';}
 if(five_only)std::cerr<<"four7 "<<four7_basic<<' '<<four7_outer<<' '<<four7_inner<<' '<<four7_both<<'\n';
 if(argc>6||five_only){std::cerr<<"five capacity";for(auto [k,v]:five_caps)std::cerr<<' '<<k<<':'<<v;std::cerr<<" profiles";for(auto [k,v]:five_shapes){std::cerr<<' ';for(auto x:k)std::cerr<<x<<',';std::cerr<<':'<<v;}std::cerr<<'\n';}
 std::cerr<<"eligible "<<feasible;for(auto x:allgen)std::cerr<<' '<<x.first<<':'<<x.second<<'/'<<somegen[x.first];std::cerr<<'\n';
}

