#define D445_LIBRARY
#include "binary425_D445_nine_highs_with_small_projected_palette.cpp"
#include <sstream>
struct Form{U a=0,b=0;void add(Form t){a^=t.a;b^=t.b;}};
struct Lin{
 array<Form,24>P{};
 bool add(Form r){while(r.a){int i=31-__builtin_clz(r.a);if(P[i].a)r.add(P[i]);else{P[i]=r;return true;}}return !r.b;}
};
struct H{U a,b,q,t,z;};
struct R{U a,q,b,i;};
vector<U>rels(const vector<R>&X,E&K){
 array<U,8>P{};vector<U>O;
 for(U i=0;i<X.size();i++){
  U v=pm(X[i].a,X[i].q,2),z=1u<<i;
  while(v){int j=31-__builtin_clz(v);if(P[j])v^=P[j],z^=K.A[j];else{P[j]=v;K.A[j]=z;++K.r;break;}}
  if(!v)O.push_back(z);
 }
 K=E{};for(auto r:X)K.ins(pm(r.a,r.q,2));
 return O;
}
Form coefficient(const vector<R>&X,U mask,int p){
 Form F{};for(U s=mask;s;s&=s-1){const auto&u=X[__builtin_ctz(s)];if(u.a>>(p/3)&1)F.add({1u<<(3*u.i+p%3),u.b>>(p%3)&1});}
 return F;
}
bool constraints(Lin&J,const vector<R>&X,const vector<U>&V,U g){
 int p=g?__builtin_ctz(g):-1;
 for(U s:V){
  Form v{};if(g)v=coefficient(X,s,p);
  for(int j=0;j<12;j++)if(j!=p){auto f=coefficient(X,s,j);if(g>>j&1)f.add(v);if(!J.add(f))return false;}
 }
 return true;
}
struct Solve {
 const C&F;
 array<vector<H>,4>D;vector<H>S;
 uint64_t selections=0,pre=0,tests=0,ok=0;
 template<class T> Solve(const C&F,const T&A,const T&B):F(F){
  for(U i=0;i<4;i++)for(U q=1;q<=3;q++)for(U a=A.P[q-1];a;a&=a-1){
   U u=__builtin_ctz(a),v=u^F.a[i];if((B.P[q-1]>>v&1)&&F.Z[i][u])D[i].push_back({u,v,q,i,F.Z[i][u]});
  }
 }
 bool finish(){
  ++selections;
  vector<R>A,B,P;for(U i=0;i<S.size();i++){const auto h=S[i];A.push_back({h.a,h.q,0,i});B.push_back({h.b,h.q,F.b[h.t],i});}
  E L1,L2;auto W1=rels(A,L1),W2=rels(B,L2);
  if(L1.r<2||L2.r<4)return false;++pre;
  Lin L;for(U k=0;k<6;k++)assert(L.add({1u<<k,0}));
  if(!constraints(L,B,W2,0))return false;
  bool any=false;
  for(U k=0;k<4;k++)for(U l=k+1;l<4;l++){
   U x=pm(F.a[k],F.b[k],3),y=pm(F.a[l],F.b[l],3);++tests;auto M=L;E G;assert(G.ins(x)&&G.ins(y));bool pass=true;
   for(U q:W1){
    array<Form,12> P;for(int z=0;z<12;z++)P[z]=coefficient(A,q,z);
    for(int z=11;z>=0;z--)if(G.A[z]){for(int j=0;j<z;j++)if(G.A[z]>>j&1)P[j].add(P[z]);P[z]={};}
    for(auto g:P)if(!M.add(g))pass=false;
    if(!pass)break;
   }
   if(!pass)continue;
   for(size_t p=0;p<W1.size();p++)for(size_t q=p+1;q<W1.size();q++)for(U u:{x,y,x^y})for(U v:{x,y,x^y})if(u!=v){
    auto T=M;bool pass=true;
    for(int z=0;z<12;z++)if(G.A[z]){
     auto a=coefficient(A,W1[p],z),b=coefficient(A,W1[q],z);a.b^=u>>z&1;b.b^=v>>z&1;
     if(!T.add(a)||!T.add(b)){pass=false;break;}
    }
    if(pass){++ok;any=true;}
   }
  }
  return any;
 }
 bool dfs(int k,E P){
  if(k==4)return finish();
  bool any=false;
  for(size_t i=0;i<D[k].size();i++)for(size_t j=i+1;j<D[k].size();j++){
   const auto a=D[k][i],b=D[k][j];if(a.q==b.q)continue;auto Q=P;
   if(!Q.ins(a.z)||!Q.ins(b.z))continue;
   S.push_back(a);S.push_back(b);any|=dfs(k+1,Q);S.pop_back();S.pop_back();
  }
  return any;
 }
};
int main(int argc,char**argv){
 int mode=stoi(argv[1]);unsigned lo=stoul(argv[2]),hi=stoul(argv[3]);
 array<C,3>F{C({1,2,4,8}),C({1,2,3,4}),C({1,2,4,7})};
 array<array<uint64_t,5>,3>H{};uint64_t pairs=0,charts=0;
 auto run=[&]<class T>(const T&A,const T&B,int k,int i,int j,int o){
  Solve P(F[k],A,B);bool yes=P.dfs(0,{});
  array<uint64_t,5>d{P.selections,P.pre,P.tests,P.ok,uint64_t(yes)};for(int u=0;u<5;u++)H[k][u]+=d[u];
  if(yes)cout<<"LIFT "<<k<<' '<<i<<' '<<j<<' '<<o<<' '<<P.ok<<'\n';
 };
 if(mode==44){
  vector<Sub>A,B;vector<U>V;for(U a=1;a<16;a++)for(U q=1;q<4;q++)V.push_back(pm(a,q,2));gen(A,V,4);B=A;
  string s;while(getline(cin,s))if(s.starts_with("PASS ")){
   if(++charts<=lo)continue;if(charts>hi)break;int k,i,j,f;istringstream I(s.substr(5));I>>k>>i>>j>>f;assert(I);
   assert(!f);run(A[i],B[j],k,i,j,0);run(B[j],A[i],k,i,j,1);
  }
 }else{
  assert(mode==26);auto A=project_subspaces(2),B=project_subspaces(6);
  cout<<"ATLAS "<<A.size()<<' '<<B.size()<<endl;
  for(int i=lo;i<int(A.size())&&i<int(hi);i++){
   for(size_t j=0;j<B.size();j++){
    if(A[i].intersect(B[j]))continue;++pairs;
    for(int k=0;k<3;k++){
     // Exact lift DFS checks geometric rank; cheap requirement of two possible q per narrow tag.
     bool ok=true;
     for(int t=0;t<4;t++){
      int cnt=0;E E0;
      for(int q=0;q<3;q++){bool good=false;
       for(U x=A[i].P[q];x;x&=x-1){U a=__builtin_ctz(x);if((B[j].P[q]>>(a^F[k].a[t])&1)&&F[k].Z[t][a]){good=true;E0.ins(F[k].Z[t][a]);}}
       cnt+=good;
      }
      if(cnt<2||E0.r<2){ok=false;break;}
     }
     if(!ok)continue;++charts;run(A[i],B[j],k,i,j,0);
    }
   }
   if(i%100==99)cout<<"progress "<<i+1<<" pairs "<<pairs<<" charts "<<charts<<endl;
  }
 }
 cout<<"SUMMARY "<<mode<<" pairs "<<pairs<<" charts "<<charts;
 for(int k=0;k<3;k++){cout<<" case "<<k;for(auto v:H[k])cout<<' '<<v;}cout<<endl;
}
