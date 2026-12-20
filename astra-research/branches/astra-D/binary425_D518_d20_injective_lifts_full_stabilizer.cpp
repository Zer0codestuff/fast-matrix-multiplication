#define D434_LIBRARY
#define E E12
#include "binary425_D434_w7_triangle_narrow_projection.cpp"
#undef E
#include "binary425_D455_one_double_triangle_exact.cpp"
#include <sstream>
using L=uint64_t;
struct Fm{L m=0;U b=0;Fm operator^(const Fm&h)const{return {m^h.m,b^h.b};}void add(Fm h){m^=h.m;b^=h.b;}};
struct Linear{
 array<Fm,42>P{};int rank=0;
 bool add(Fm f){while(f.m){int i=63-__builtin_clzll(f.m);if(P[i].m)f.add(P[i]);else{P[i]=f;++rank;return true;}}return !f.b;}
};
struct H{U ai,bi,a,b,q,z,i;};
struct R{U a,q,off,id;Fm sig;};
struct CutL{U alpha, am,bm;};
vector<CutL> cuts(const Narrow&N){
 vector<CutL> C;
 for(U f=1;f<16;f++){E12 L;U a=0,b=0,s=0;
  for(size_t h=0;h<N.ts.size();h++){auto t=N.ts[h];U q=pm(t.a,t.b,3),v=0;for(U j=1;j<16;j++){U w=0;for(int i=0;i<4;i++)if(j>>i&1)w^=pm(N.a[i],N.b[i],3);if(w==q){v=j;break;}}
   assert(v);if(__builtin_parity(v&f)){s|=1u<<h;a|=1u<<t.a;b|=1u<<t.b;}else L.ins(q);
  }
  if(L.r==3)C.push_back({s,a,b});
 }
 return C;
}
vector<U> relations(const vector<R>&V){
 array<U,8>P{},Q{};vector<U>W;
 for(size_t i=0;i<V.size();i++){U x=pm(V[i].a,V[i].q,2),z=1u<<i;
  while(x){int j=31-__builtin_clz(x);if(P[j])x^=P[j],z^=Q[j];else{P[j]=x;Q[j]=z;break;}}
  if(!x)W.push_back(z);
 }
 return W;
}
array<Fm,12> polys(const vector<R>&V,U mask,U ghost){
 array<Fm,12>P{};Fm sg;
 for(U j=mask;j;j&=j-1){
  const auto&t=V[__builtin_ctz(j)];sg.add(t.sig);
  for(int a=0;a<4;a++)if(t.a>>a&1)for(int b=0;b<3;b++)P[3*a+b].add({1ull<<(3*t.id+b),t.off>>b&1});
 }
 for(U g=ghost;g;g&=g-1)P[__builtin_ctz(g)].add(sg);
 return P;
}
bool contribute(Linear&L,const vector<R>&V,U ghost){
 for(U mask:relations(V))for(auto p:polys(V,mask,ghost))if(!L.add(p))return false;
 return true;
}
struct Pct{U am,bm;vector<pair<U,U>> p;};
Pct project(const Sub&X){
 Pct C{};
 for(int q=0;q<3;q++)for(U s=X.P[q];s;s&=s-1){U a=__builtin_ctz(s);C.am|=1u<<a;C.bm|=1u<<q;C.p.push_back({a,U(q+1)});}
 return C;
}
struct Finish510 {
 const Narrow&N;const Sub&A;const Sub&B;const vector<H>&H0;array<U,3>M;
 Solve455 G;Alg O;set<array<array<U,20>,3>>seen;
 uint64_t assignments=0,geometry=0,padded=0,cases=0;
 Finish510(const Narrow&N,const Sub&A,const Sub&B,const vector<H>&H0,array<U,3>M):N(N),A(A),B(B),H0(H0),M(M){}
 using TS=array<Physical,3>;
 array<array<U,20>,3> keys(const TS&T){
  array<array<U,20>,3>K{};for(int u=0;u<3;u++)for(int k=0;k<20;k++)if(T[u].E[k]){
   U x=T[u].E[k];for(int j=k-1;j>=0;j--)if(x>>j&1)x^=K[u][j];K[u][k]=x;
  }
  return K;
 }
 bool fill(TS T,Physical J,Physical P){
  if(!seen.insert(keys(T)).second)return false;
  const int d1=dim(A),d2=dim(B);
  int k=T[1].B.size()<size_t(d1)?1:T[2].B.size()<size_t(d2)?2:0;
  if(!k){assert(J.B.size()==13);++cases;return G.probe(T,O);}
  auto&X=k==1?A:B;set<U>D;
  for(auto u:universe){U q=u.b>>3;if(!q||!(X.P[q-1]>>u.a&1)||!P.rem(u.x))continue;U x=T[k].rem(u.x);if(!D.insert(x).second)continue;
   auto Q=P,W=J;auto T0=T;assert(T0[k].insert(u.x)&&Q.insert(u.x)&&W.insert(u.x));++padded;
   if(fill(T0,W,Q))return true;
  }
  return false;
 }
 static int dim(const Sub&A){int d=0;for(auto u:A.M)d+=__builtin_popcountll(u);assert(d&&!(d&(d-1)));return __builtin_ctz(d);}
 bool run(L w){
  ++assignments;
  TS T;Physical J;
  for(int z=0;z<4;z++){U x=pm(N.a[z],N.b[z]);assert(T[0].insert(x)&&J.insert(x));}
  vector<U>D;
  for(U i=0;i<8;i++){
   U t,b1,b2,w0=U(w>>(3*i)&7),n=0;
   if(i<7){auto h=H0[i];t=h.q;b1=h.a;b2=h.b;n=h.bi;D.push_back(pm(b1,n));}
   else{t=M[2];b1=M[0];b2=M[1];}
   U p=pm(b1,(t<<3)|w0),q=pm(b2,(t<<3)|(w0^n));
   if(T[1].insert(p)&&!J.insert(p))return false;
   if(T[2].insert(q)&&!J.insert(q))return false;
  }
  if(T[1].B.size()>size_t(dim(A))||T[2].B.size()>size_t(dim(B)))return false;
  auto F=J;for(U z:D)if(!F.insert(z))return false;
  ++geometry;return fill(T,J,F);
 }
 bool complete(const Linear&J){
  vector<int> free;for(int i=0;i<24;i++)if(!J.P[i].m)free.push_back(i);assert(free.size()<=24);
  for(unsigned f=0;f<1u<<free.size();f++){
   L x=0;for(U u=f;u;u&=u-1)x|=1ull<<free[__builtin_ctz(u)];
   for(int i=0;i<24;i++)if(J.P[i].m)if((__builtin_parityll(J.P[i].m&x)^J.P[i].b)!=0)x|=1ull<<i;
   if(run(x))return true;
  }
  return false;
 }
};
uint64_t assigns510=0,geom510=0,pad510=0,cases510=0,signs510=0,passes510=0,pre510=0;
struct PCut{U s,am,bm;array<U,3>P{};};
vector<PCut> projected512(const Sub&X,int d){
 array<U,8>P{},Q{};vector<PCut>C;
 for(int k=0;k<d;k++){
  U a=X.K[k],z=1u<<k;
  while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],z^=Q[j];else{P[j]=a;Q[j]=z;break;}}
 }
 array<array<U,16>,3>coords{};
 for(U q=1;q<=3;q++)for(U s=X.P[q-1];s;s&=s-1){
  U u=__builtin_ctz(s),a=pm(u,q,2),z=0;
  while(a){int j=31-__builtin_clz(a);assert(P[j]);a^=P[j];z^=Q[j];}
  coords[q-1][u]=z;
 }
 for(U f=1;f<1u<<d;f++){
  E12 T;PCut C0{f,0,0,{}};
  for(U q=1;q<=3;q++)for(U s=X.P[q-1];s;s&=s-1){
   U u=__builtin_ctz(s);
   if(__builtin_parity(coords[q-1][u]&f)){C0.P[q-1]|=1u<<u;C0.am|=1u<<u;C0.bm|=1u<<(q-1);}
   else T.ins(pm(u,q,2));
  }
  if(T.r+1==unsigned(d))C.push_back(C0);
 }
 return C;
}

struct Solve516{
 const Narrow&N;const Sub&A;const Sub&B;const PCut&C;const PCut&D;
 array<vector<H>,7>groups;vector<H> menu,S;vector<array<U,3>>common;
 uint64_t selections=0,individual=0,lin=0;
 Solve516(const Narrow&N,const Sub&A,const Sub&B,const PCut&C,const PCut&D,U sign):N(N),A(A),B(B),C(C),D(D){
  for(size_t i=0;i<N.ts.size();i++){const auto&t=N.ts[i];for(U q=1;q<=3;q++)for(U s=A.P[q-1];s;s&=s-1){
   U a=__builtin_ctz(s),b=a^t.a;if(!(B.P[q-1]>>b&1))continue;
   if(((sign>>i)^(C.P[q-1]>>a)^(D.P[q-1]>>b))&1)continue;
   if(U z=t.Z[a])menu.push_back({t.a,t.b,a,b,q,z,U(i)});
  }}
  for(U q=1;q<=3;q++)for(U a=C.P[q-1];a;a&=a-1)for(U b=D.P[q-1];b;b&=b-1){
   U u=__builtin_ctz(a),v=__builtin_ctz(b);if(u!=v)common.push_back({u,v,q});
  }
 }
 bool finish(E12 J){
  ++selections;
  vector<R>R1,R2;Linear L;U Qs=0;int fixed=0;
  for(U i=0;i<S.size();i++){
   const auto&h=S[i];R1.push_back({h.a,h.q,0,i,{}});R2.push_back({h.b,h.q,h.bi,i,{}});
   if(fixed<2&&!(Qs>>h.q&1)){Qs|=1u<<h.q;++fixed;for(U k=0;k<3;k++)assert(L.add({1ull<<(3*i+k),0}));}
  }
  E12 K=N.K;for(auto u:J.A)if(u)K.ins(u);assert(K.r==11);U f=0;for(int u=0;u<12;u++)if(K.rem(1u<<u))f|=1u<<u;
  if(!contribute(L,R1,0)||!contribute(L,R2,0))return false;++individual;
  for(auto M:common){
   auto G=L;R1.push_back({M[0],M[2],0,7,{}});R2.push_back({M[1],M[2],0,7,{}});
   if(contribute(G,R1,0)&&contribute(G,R2,0)){
    vector<R>AB=R1;AB.insert(AB.end(),R2.begin(),R2.end());bool ok=true,has=false;array<Fm,12>first{};
    for(auto m:relations(AB)){
     U p=0;for(U z=m&255;z;z&=z-1){const auto&h=R1[__builtin_ctz(z)];p^=pm(h.a,h.q,2);}
     if(!p)continue; // Each side relation then vanishes independently.
     auto O=polys(AB,m,0);
     if(!has){has=true;first=O;Fm S;for(U q=f;q;q&=q-1)S.add(first[__builtin_ctz(q)]);S.b^=1;ok&=G.add(S);}
     else for(int j=0;j<12&&ok;j++)ok&=G.add(O[j]^first[j]);
     if(!ok)break;
    }
    if(ok){
     ++lin;Finish510 K(N,A,B,S,M);
     bool found=K.complete(G);
     assigns510+=K.assignments;geom510+=K.geometry;pad510+=K.padded;cases510+=K.cases;signs510+=K.G.signs;passes510+=K.G.pass;pre510+=K.G.pre;
     if(found){cout<<"EXACT_SUCCESS_TERMS "<<K.O.size()<<endl;for(auto t:K.O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';exit(0);}
    }
   }
   R1.pop_back();R2.pop_back();
  }
  return false;
 }
 void dfs(size_t p,E12 J){
  if(S.size()==7){finish(J);return;}
  auto P=J;for(size_t i=p;i<menu.size();i++)P.ins(menu[i].z);if(P.r<7)return;
  for(size_t i=p;i+7-S.size()<=menu.size();i++){
   auto Q=J;if(!Q.ins(menu[i].z))continue;
   S.push_back(menu[i]);dfs(i+1,Q);S.pop_back();
  }
 }
};

struct Map518{
 array<U,4>P{},Q{};int r=0;
 bool add(U a,U b){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return true;}}return b==0;}
 U app(U a)const{U b=0;while(a){int j=31-__builtin_clz(a);assert(P[j]);a^=P[j];b^=Q[j];}return b;}
 bool injective()const{E12 H;for(U u:Q)H.ins(u);return int(H.r)==r;}
};
vector<array<U,16>> stab518(const Narrow&N){
 set<array<U,16>>G;size_t n=N.ts.size();array<size_t,4>Z{};
 auto exec=[&](){
  Map518 A,B;
  for(int j=0;j<4;j++)if(!A.add(N.a[j],N.ts[Z[j]].a)||!B.add(N.b[j],N.ts[Z[j]].b))return;
  if(!A.injective()||!B.injective())return;assert(B.r==3&&(A.r==3||A.r==4));
  int k=-1;for(int u=0;u<4;u++)if(!A.P[u])k=u;
  for(U a=1;a<16;a++){
   auto T=A;if(k>=0){T.P[k]=1u<<k;T.Q[k]=a;++T.r;if(!T.injective())continue;}
   array<U,16>g{};for(U u=0;u<16;u++)g[u]=T.app(u);G.insert(g);
   if(k<0)break;
  }
 };
 auto dfs=[&](auto&&self,int k,U used)->void{
  if(k==4){exec();return;}
  for(size_t j=0;j<n;j++)if(!(used>>j&1)){Z[k]=j;self(self,k+1,used|(1u<<j));}
 };
 dfs(dfs,0,0);assert(!G.empty());return {G.begin(),G.end()};
}
struct Atlas518{
 const vector<Sub>&X;map<array<uint64_t,4>,int>I;map<array<U,16>,vector<int>>cache;vector<array<int,6>>Q;
 Atlas518(const vector<Sub>&X):X(X),Q(X.size()){
  for(size_t i=0;i<X.size();i++)I[X[i].M]=i;
  vector<array<U,4>>maps;for(U a=1;a<4;a++)for(U b=1;b<4;b++)if(a!=b)maps.push_back({0,a,b,a^b});
  for(size_t i=0;i<X.size();i++)for(int k=0;k<6;k++){
   array<uint64_t,4>Z{};
   for(U w=0;w<256;w++)if(X[i].M[w>>6]>>(w&63)&1){U v=0;for(int j=0;j<4;j++)v|=maps[k][(w>>(2*j))&3]<<(2*j);Z[v>>6]|=1ull<<(v&63);}
   assert(I.contains(Z));Q[i][k]=I.at(Z);
  }
 }
 const vector<int>& amap(const array<U,16>&g){
  auto [it,ins]=cache.try_emplace(g);auto &R=it->second;if(!ins)return R;
  array<U,256>map{};for(U x=0;x<256;x++){U a=0,b=0;for(int k=0;k<4;k++){a|=(x>>(2*k)&1)<<k;b|=(x>>(2*k+1)&1)<<k;}map[x]=pm(g[a],1,2)|pm(g[b],2,2);}
  R.resize(X.size());for(size_t i=0;i<X.size();i++){
   array<uint64_t,4>Z{};
   for(U j=0;j<4;j++)for(U w=0;w<64;w++)if(X[i].M[j]>>w&1){U v=map[64*j+w];Z[v>>6]|=1ull<<(v&63);}
   assert(I.contains(Z));R[i]=I.at(Z);
  }
  return R;
 }
};
int main(int argc,char**argv){
 unsigned lo=stoul(argv[1]),hi=stoul(argv[2]);vector<Sub>A,B;vector<U>V;
 for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 gen(A,V,4);gen(B,V,5);auto T=narrow();
 Atlas518 U1(A),U2(B);vector<vector<pair<const vector<int>*,const vector<int>*>>>stab;
 for(const auto&N:T){vector<pair<const vector<int>*,const vector<int>*>>S;for(const auto&g:stab518(N))S.push_back({&U1.amap(g),&U2.amap(g)});stab.push_back(S);}
 map<array<int,3>,bool> keepmap;uint64_t kept=0;
 vector<vector<PCut>>F1,F2;for(auto&a:A)F1.push_back(projected512(a,4));for(auto&b:B)F2.push_back(projected512(b,5));
 uint64_t n=0,test=0,ind=0,lin=0;string s;
 while(getline(cin,s))if(s.starts_with("SIGN ")){
  if(++n<=lo)continue;if(n>hi)break;
  int k,i,j;U sm,a,b;string w;istringstream I(s.substr(5));I>>k>>i>>j>>w>>sm>>a>>b;assert(I);
  auto [h,newentry]=keepmap.try_emplace({k,i,j},true);
  if(newentry)for(auto [A,B]:stab[k]){
   int u=(*A)[i],v=(*B)[j];for(int c=0;c<6;c++)if(pair{U1.Q[u][c],U2.Q[v][c]}<pair{i,j}){h->second=false;break;}if(!h->second)break;
  }
  if(!h->second)continue;++kept;
  const auto*p=&F1[i][0],*q=&F2[j][0];
  for(const auto&t:F1[i])if(t.s==a){p=&t;break;}
  for(const auto&t:F2[j])if(t.s==b){q=&t;break;}
  assert(p->s==a&&q->s==b);
  Solve516 G(T[k],A[i],B[j],*p,*q,sm);G.dfs(0,{});test+=G.selections;ind+=G.individual;lin+=G.lin;
  if(n%1000==0)cout<<"progress "<<n<<" subsets "<<test<<" affine "<<lin<<" assignments "<<assigns510<<" full "<<cases510<<endl;
 }
 cout<<"SUMMARY inputs "<<n<<" kept "<<kept<<" subsets "<<test<<" independent lifts "<<ind<<" affine "<<lin<<" assignments "<<assigns510<<" geometry "<<geom510<<" pads "<<pad510<<" cases "<<cases510<<" signs "<<signs510<<" contacts "<<passes510<<" bases7 "<<pre510<<endl;
}
