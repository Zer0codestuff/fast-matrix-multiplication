#define D295_LIBRARY
#include "binary425_D295_all_B4_unique_active_rays.cpp"
using std::vector;
using std::array;
struct Rect311 {LPair P,Q,R;U Z;};
vector<LPair> tags(const T4&a,const T4&b){
 vector<LPair>S;
 for(U m=1;m<16;m++){
  int j=low(m);U u=a[j],v=0;bool ok=true;
  for(U w=m;w;w&=w-1)if(a[low(w)]!=u){ok=false;break;}else v^=b[low(w)];
  if(ok)S.push_back({u,v,pm(u,v)});
 }
 return S;
}
bool build311(const array<vector<LPair>,3>&Q,const vector<Rect311>&H,Alg&O){
 vector<array<U,2>>AB;
 U P[3]{3,5,1};
 auto push=[&](U a,U b,U W){for(U p=1;p<4;p++)for(U q=1;q<4;q++){
    U z=(p&1?q:0)^((p&2?q:0)<<2);if(z==W)AB.push_back({LA(a,p),LB(b,q)});
 }};
 for(int h=0;h<3;h++){
   Physical L;
   for(auto [a,b,x]:Q[h])if(L.insert(x))for(U W:{P[h],P[h]^9u})push(a,b,W);
 }
 for(U W:{2u,4u,15u})push(1,1,W);
 for(auto t:H)AB.push_back({LA(t.P.a,1)^LA(t.Q.a,2),LB(t.Q.b,1)^LB(t.P.b,2)});
 assert(AB.size()==32);
 E EV;for(int k=0;k<32;k++)EV.add(dy(AB[k][0],AB[k][1],10),1ull<<k);
 assert(EV.Q.size()==32);
 O.resize(32);for(int k=0;k<32;k++){O[k][0]=AB[k][0];O[k][1]=AB[k][1];}
 for(int a=0;a<4;a++)for(int b=0;b<5;b++){
   V Z;for(int k=0;k<2;k++)Z.set((2*a+k)*10+5*k+b);
   B x=0;assert(EV.solve(Z,x));
   for(B u=x;u;u&=u-1)O[low(u)][2]|=1u<<(4*b+a);
 }
 assert(replay(O));return true;
}
struct St{
 Physical E,T;
 vector<LPair>B;
 bool push(Rect311 t){
  if(T.insert(t.R.x)){
   if(T.B.size()>5||!E.insert(t.R.x))return false;
   B.push_back(t.R);
  }
  return E.insert(t.Z);
 }
};
struct Solve311{
 T4 a,b,c,f;
 array<vector<LPair>,2> F;
 vector<Rect311> H,chosen;
 Alg out;
 uint64_t charts=0,passed=0,nodes=0,finish=0,paritypass=0;
 bool final(const St&S){
  // If H2 has dimension four, D309 handles all H4 palettes.
  if(S.T.B.size()!=5)return false;
  array<Physical,3>K;
  for(int j=0;j<2;j++)for(auto t:F[j])assert(K[j].insert(t.x));
  K[2]=S.T;
  array<Physical,2>XY;
  for(auto t:chosen){XY[0].insert(t.P.x);XY[1].insert(t.Q.x);}
  if(XY[0].B.size()!=4||XY[1].B.size()!=4)return false;
  ++finish;
  struct W{U code;vector<LPair>L;};
  array<vector<W>,3>opts;
  for(int j=0;j<3;j++){
   array<U,9>V{};
   for(int i=0;i<9;i++){
    auto t=chosen[i];U x=j==0?t.P.x:j==1?t.Q.x:t.R.x;
    assert(K[j].coord(x,V[i]));
   }
   for(U sign=1;sign<(1u<<K[j].B.size());sign+=2){
    U r=0;for(int i=0;i<9;i++)if(__builtin_parity(sign&V[i]))r|=1u<<i;
    Physical D;vector<LPair>L;
    for(auto t:universe){U z=0;if(K[j].coord(t.x,z)&&!__builtin_parity(z&sign)&&D.insert(t.x))L.push_back(t);}
    if(D.B.size()+1==K[j].B.size())opts[j].push_back({r,L});
   }
   if(opts[j].empty())return false;
  }
  for(const auto&A:opts[0])for(const auto&B:opts[1])for(const auto&C:opts[2])if(!(A.code^B.code^C.code)){
   ++paritypass;return build311({A.L,B.L,C.L},chosen,out);
  }
  return false;
 }
 bool dfs(size_t lo,const St&S){
  ++nodes;
  if(chosen.size()==9)return final(S);
  auto E=S.E;for(size_t i=lo;i<H.size();i++)E.insert(H[i].Z);
  if(E.B.size()<S.E.B.size()+9-chosen.size())return false;
  for(size_t i=lo;i+9-chosen.size()<=H.size();i++){
   auto T=S;if(!T.push(H[i]))continue;
   chosen.push_back(H[i]);
   if(dfs(i+1,T))return true;
   chosen.pop_back();
  }
  return false;
 }
 bool chart(T4 C,T4 B){
  c=C;f=B;
  Physical P0;
  for(int i=0;i<4;i++)P0.insert(pm(a[i],b[i]));
  assert(P0.B.size()==4);
  for(int i=1;i<4;i++)if(!P0.insert(pm(c[i],f[i])))return false;
  assert(c[0]==a[0]&&f[0]==b[0]&&P0.B.size()==7);
  ++charts;
  const auto P=tags(a,b),Q=tags(c,f);
  H.clear();chosen.clear();
  for(auto p:P)for(auto q:Q)if(p.a!=q.a&&p.b!=q.b){
   U tmp=pm(p.a^q.a,p.b^q.b); // actual third wrong dyad
   H.push_back({p,q,{p.a^q.a,p.b^q.b,tmp},pm(q.a,p.b)});
  }
  if(H.size()<9)return false;
  auto U1=P0;for(auto h:H)U1.insert(h.Z);
  if(U1.B.size()<16)return false;
  ++passed;
  F[0].clear();F[1].clear();
  for(int i=0;i<4;i++){F[0].push_back({a[i],b[i],pm(a[i],b[i])});F[1].push_back({c[i],f[i],pm(c[i],f[i])});}
  St S{P0,Physical{},{{1,1,1}}};S.T.insert(1);
  return dfs(0,S);
 }
};
int main(int argc,char**argv){
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 vector<pair<T4,U>>bases;
 for(U j=2;j<32;j++)for(U k=j+1;k<32;k++)for(U l=k+1;l<32;l++){
   T4 t{1,j,k,l};U s=span5(t);if(__builtin_popcount(s)==16&&s!=65535)bases.emplace_back(t,s);
 }
 vector<T4>AA;
 for(U b=1;b<16;b++)for(U c=1;c<16;c++)for(U d=1;d<16;d++){
   T4 a{1,b,c,d};Physical P0;for(U x:a)P0.insert(x);if(P0.B.size()>=3)AA.push_back(a);
 }
 U rel=atoi(argv[1]);int lo=atoi(argv[2]),hi=atoi(argv[3]);
 auto G=group(rel);erase_if(G,[](const auto&g){return g[1]!=1;});
 Solve311 S;S.a=chartA(rel);S.b={1,2,4,8};int scope=0;
 for(auto [b,u]:bases){
   bool keep=true;
   for(auto &g:G){
    T4 t{g[b[0]],g[b[1]],g[b[2]],g[b[3]]};sort(t.begin(),t.end());
    if(t<b){keep=false;break;}
   }
   if(!keep)continue;int i=scope++;if(i<lo||i>=hi)continue;
   for(auto a:AA)if(S.chart(a,b)){
      cout<<"SUCCESS rel "<<rel<<" normalized Q "<<i<<" rank "<<S.out.size()<<endl;
      for(auto t:S.out)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
   }
   if(i%20==19)cout<<"progress "<<i+1<<" charts "<<S.charts<<" prepass "<<S.passed<<" dfs "<<S.nodes<<" leaves "<<S.finish<<endl;
 }
 cout<<"SUMMARY rel "<<rel<<" Q "<<scope<<" charts "<<S.charts<<" prepass "<<S.passed<<" dfs "<<S.nodes<<" leaves "<<S.finish<<" parity "<<S.paritypass<<endl;
}
