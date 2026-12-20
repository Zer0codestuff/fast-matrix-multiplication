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
 push(1,1,15u);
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

struct Mask{U e;vector<LPair> L;};
struct St321{
 Physical E,F,T;
 vector<LPair>B;
 uint64_t allow=~0ull;
 size_t count=0;
 bool push(Rect311 t,uint64_t m){
  if(!(allow&=m))return false;
  if(T.insert(t.R.x)){
   if(T.B.size()>5||!F.insert(t.R.x))return false;
   B.push_back(t.R);E.insert(t.R.x);
  }
  E.insert(t.Z);++count;
  return E.B.size()+1>=F.B.size()+count;
 }
};
struct Solve311{
 T4 a,b,c,f;
 array<vector<LPair>,2> F;
 array<vector<Mask>,2> M;
 vector<Rect311> H,chosen;
 vector<uint64_t> W;
 Alg out;
 uint64_t charts=0,passed=0,nodes=0,finish=0,capnodes=0,capleaf=0;
 bool extension(const array<vector<LPair>,2>&Q,const vector<LPair> &H0,Physical P,Physical E,Physical C,vector<LPair>&adds,int lo){
  ++capnodes;
  if(C.B.size()==5){
   U s=0;
   if(P.coord(1,s))return false;
   ++capleaf;auto R=H0;R.insert(R.end(),adds.begin(),adds.end());
   return build311({Q[0],Q[1],R},chosen,out);
  }
  for(int j=lo;j<(int)universe.size();j++){
   auto t=universe[j];auto A=P,B=E,D=C;
   if(!A.insert(t.x)||!B.insert(t.x)||!D.insert(t.x))continue;
   adds.push_back(t);
   if(extension(Q,H0,A,B,D,adds,j+1))return true;
   adds.pop_back();
  }
  return false;
 }
 bool final(const St321&S){
  ++finish;
  for(uint64_t u=S.allow;u;u&=u-1){
   int i=__builtin_ctzll(u)/8,j=__builtin_ctzll(u)%8;
   if(i>=(int)M[0].size()||j>=(int)M[1].size())abort();
   array<vector<LPair>,2>Q{M[0][i].L,M[1][j].L};
   Physical P;
   for(auto G:Q)for(auto t:G)assert(P.insert(t.x));
   assert(P.B.size()==6);
   bool good=true;for(auto t:S.B)if(!P.insert(t.x)){good=false;break;}
   if(!good)continue;
   Physical E=P;bool independent=true;
   for(auto h:chosen){
    U u0=0;Physical K;for(auto t:F[0])assert(K.insert(t.x));
    assert(K.coord(h.P.x,u0));
    if(!E.insert(h.Z^(__builtin_parity(u0&M[0][i].e)?1u:0u))){independent=false;break;}
   }
   if(!independent)continue;
   vector<LPair>adds;
   if(extension(Q,S.B,P,E,S.T,adds,0))return true;
  }
  return false;
 }
 bool dfs(size_t lo,const St321&S){
  ++nodes;
  if(chosen.size()==9)return final(S);
  auto E=S.E;for(size_t i=lo;i<H.size();i++)if(S.allow&W[i])E.insert(H[i].Z);
  if(E.B.size()+1<S.F.B.size()+9)return false;
  for(size_t i=lo;i+9-chosen.size()<=H.size();i++){
   auto T=S;if(!T.push(H[i],W[i]))continue;
   chosen.push_back(H[i]);
   if(dfs(i+1,T))return true;
   chosen.pop_back();
  }
  return false;
 }
 bool chart(T4 C,T4 B){
  c=C;f=B;
  array<Physical,2> D;
  F[0].clear();F[1].clear();
  for(int i=0;i<4;i++){F[0].push_back({a[i],b[i],pm(a[i],b[i])});F[1].push_back({c[i],f[i],pm(c[i],f[i])});}
  Physical P0;
  for(int k=0;k<2;k++)for(auto t:F[k]){assert(D[k].insert(t.x));P0.insert(t.x);}
  if(P0.B.size()!=7)return false;
  assert(c[0]==a[0]&&f[0]==b[0]);
  ++charts;
  const auto P=tags(a,b),Q=tags(c,f);
  H.clear();W.clear();chosen.clear();
  for(auto p:P)for(auto q:Q)if(p.a!=q.a&&p.b!=q.b){
   U tmp=pm(p.a^q.a,p.b^q.b);
   H.push_back({p,q,{p.a^q.a,p.b^q.b,tmp},pm(q.a,p.b)});
  }
  if(H.size()<9)return false;
  auto U1=P0;for(auto h:H)U1.insert(h.Z);
  if(U1.B.size()<P0.B.size()+8)return false;
  for(int k=0;k<2;k++){
   M[k].clear();
   for(U e=1;e<16;e+=2){
    Physical L;vector<LPair>B;
    for(auto t:k==0?P:Q){U v=0;assert(D[k].coord(t.x,v));if(!__builtin_parity(v&e)&&L.insert(t.x))B.push_back(t);}
    if(L.B.size()==3)M[k].push_back({e,B});
   }
   if(M[k].empty())return false;
  }
  uint64_t mask=0;
  for(int i=0;i<(int)M[0].size();i++)for(int j=0;j<(int)M[1].size();j++){
   Physical L;
   for(auto t:M[0][i].L)L.insert(t.x);
   for(auto t:M[1][j].L)L.insert(t.x);
   if(L.B.size()==6)mask|=1ull<<(8*i+j);
  }
  if(!mask)return false;
  for(auto h:H){
   U a=0,b=0;assert(D[0].coord(h.P.x,a)&&D[1].coord(h.Q.x,b));
   uint64_t m=0;
   for(int i=0;i<(int)M[0].size();i++)for(int j=0;j<(int)M[1].size();j++)
    if(!__builtin_parity((M[0][i].e&a)|((M[1][j].e&b)<<4)))m|=1ull<<(8*i+j);
   W.push_back(m);
  }
  ++passed;
  St321 S{P0,P0,Physical{},{},mask,0};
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
 cout<<"SUMMARY rel "<<rel<<" Q "<<scope<<" charts "<<S.charts<<" prepass "<<S.passed<<" dfs "<<S.nodes<<" leaves "<<S.finish<<" completion nodes "<<S.capnodes<<" exact leaves "<<S.capleaf<<endl;
}
