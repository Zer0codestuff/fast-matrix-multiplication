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
 push(1,1,2u);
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

struct E331{Rect311 h;U coord,t;};
struct Mask331{U sign;vector<LPair>L;};
struct St331{
 Physical F,E,T;
 vector<LPair>B;
 array<U,8>Z{};
 array<U,4>N{};
 size_t cap=0,count=0;
};
struct Solve311{
 T4 a,b,c,f;
 array<vector<LPair>,2> F;
 vector<Mask331>M;
 vector<E331>H,chosen;
 Alg out;
 uint64_t charts=0,passed=0,nodes=0,finish=0,lowtested=0;
 array<array<U,2>,32> masks{};
 Solve311(){
  for(U u=0;u<32;u++)for(U s=0;s<16;s++)masks[u][__builtin_parity(u&(2*s+1))]|=1u<<s;
 }
 bool advance(St331&S,const E331&e){
  if(S.N[e.t]==3)return false;
  S.N[e.t]++;
  int x=-1,y=-1;for(int j=0;j<4;j++)if(S.N[j]==3){if(x<0)x=j;else if(y<0)y=j;else return false;}
  if(y>=0){
    U a=c[x]^c[y];int z=0;while(z<4&&c[z]!=a)z++;
    if(z==4)return false;
    int l=6-x-y-z;
    if(S.N[l]>1||S.N[z]>2)return false;
  }
  if(S.T.insert(e.h.R.x)){
   if(S.T.B.size()>5)return false;
   S.B.push_back(e.h.R);
   if(!S.F.insert(e.h.R.x))return false;
   S.E.insert(e.h.R.x);
  }
  S.E.insert(e.h.Z);++S.count;
  if(S.E.B.size()+1<S.F.B.size()+S.count)return false;
  U v=0;assert(S.T.coord(e.h.R.x,v));
  bool ok=false;
  for(size_t j=0;j<M.size();j++){
   S.Z[j]&=masks[v][__builtin_parity(M[j].sign&e.coord)];
   if(S.Z[j])ok=true;
  }
  return ok;
 }
 bool final(const St331&S){
  // If T is not full, this is a geometric leaf requiring completion.
  for(auto n:S.N)if(!n)return false;
  vector<int> sat;int db=-1;
  for(int j=0;j<4;j++)if(S.N[j]==3)sat.push_back(j);else if(S.N[j]==2)db=j;
  if(sat.size()==2&&(c[sat[0]]^c[sat[1]])!=c[db])return false;
  ++finish;
  vector<Rect311>B;for(auto e:chosen)B.push_back(e.h);
  for(size_t j=0;j<M.size();j++)for(U u=S.Z[j];u;u&=u-1){
   U sign=2*low(u)+1;
   vector<LPair>R;Physical D;
   for(auto t:universe){U v=0;if(S.T.coord(t.x,v)&&!__builtin_parity(v&sign)&&D.insert(t.x))R.push_back(t);}
   if(D.B.size()!=4)continue;
   ++lowtested;
   Physical L;
   for(auto t:M[j].L)L.insert(t.x);
   for(auto t:F[1])L.insert(t.x);
   for(auto t:R)L.insert(t.x);
   U v=0;
   if(L.B.size()!=11||L.coord(1,v))continue;
   bool good=true;for(auto w:B)if(!L.insert(w.Z)){good=false;break;}if(!good)continue;
   return build311({M[j].L,F[1],R},B,out);
  }
  if(S.T.B.size()<5){
   cout<<"PENDING geometric partial bigger span "<<S.T.B.size()<<endl;
  }
  return false;
 }
 bool dfs(size_t lo,const St331&S){
  ++nodes;
  if(chosen.size()==9)return final(S);
  auto E=S.E;array<int,4> count{};
  for(size_t i=lo;i<H.size();i++)if(S.N[H[i].t]<3){E.insert(H[i].h.Z);count[H[i].t]++;}
  if(E.B.size()+1<S.F.B.size()+9)return false;
  size_t mx=0;for(int j=0;j<4;j++){if(!count[j]&&!S.N[j])return false;mx+=min(U(count[j]),3-S.N[j]);}
  if(mx<9-chosen.size())return false;
  if(!(c[0]^c[1]^c[2]^c[3]))for(int j=0;j<4;j++)if(count[j]+S.N[j]<2)return false;
  for(size_t i=lo;i+9-chosen.size()<=H.size();i++){
   auto T=S;if(!advance(T,H[i]))continue;
   chosen.push_back(H[i]);
   if(dfs(i+1,T))return true;
   chosen.pop_back();
  }
  return false;
 }
 bool chart(T4 C,T4 B){
  c=C;f=B;
  Physical T0,P0;
  F[0].clear();F[1].clear();
  for(int i=0;i<4;i++){F[0].push_back({a[i],b[i],pm(a[i],b[i])});F[1].push_back({c[i],f[i],pm(c[i],f[i])});}
  for(auto t:F[0]){T0.insert(t.x);P0.insert(t.x);}
  for(auto t:F[1])P0.insert(t.x);
  if(P0.B.size()!=8)return false;
  ++charts;
  const auto P=tags(a,b),Q=tags(c,f);
  const bool wt4=!(c[0]^c[1]^c[2]^c[3]);U aa=span5(c),bb=span5(f);
  assert(Q.size()==4);
  H.clear();chosen.clear();
  auto U1=P0;array<int,4> ct{};
  for(auto p:P)for(int j=0;j<4;j++){
   auto q=Q[j];
   if(p.a==q.a||p.b==q.b)continue;
   if(wt4&&((aa>>p.a&1)!=(bb>>p.b&1)))continue;
   U tmp=pm(p.a^q.a,p.b^q.b),z=pm(q.a,p.b),m=0;
   U1.insert(z);assert(T0.coord(p.x,m));
   H.push_back({{p,q,{p.a^q.a,p.b^q.b,tmp},z},m,U(j)});ct[j]++;
  }
  if(wt4&&!all_of(ct.begin(),ct.end(),[](int c){return c>=2;}))return false;
  if(H.size()<9||U1.B.size()<P0.B.size()+8||!all_of(ct.begin(),ct.end(),[](int c){return c>0;}))return false;
  M.clear();
  for(U s=1;s<16;s+=2){
   vector<LPair>B;
   Physical P1;
   for(auto t:P){
    U u=0;assert(T0.coord(t.x,u));
    if(!__builtin_parity(u&s)&&P1.insert(t.x))B.push_back(t);
   }
   if(P1.B.size()!=3)continue;
   for(auto t:F[1])P1.insert(t.x);
   if(P1.B.size()!=7)continue;
   M.push_back({s,B});
  }
  if(M.empty())return false;
  sort(H.begin(),H.end(),[&](const E331&A,const E331&B){return pair<int,int>(ct[A.t],A.t)<pair<int,int>(ct[B.t],B.t);});
  ++passed;
  St331 S;S.F=P0;S.E=P0;S.cap=P0.B.size();S.T.insert(1);S.B.push_back({1,1,1});
  for(size_t j=0;j<M.size();j++)S.Z[j]=65535;
  return dfs(0,S);
 }
};
int main(int argc,char**argv){
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 vector<pair<T4,U>>bases;
 for(U i=1;i<32;i++)for(U j=i+1;j<32;j++)for(U k=j+1;k<32;k++)for(U l=k+1;l<32;l++){
   T4 t{i,j,k,l};U s=span5(t);if(__builtin_popcount(s)==16&&s!=65535)bases.emplace_back(t,s);
 }
 U rel=atoi(argv[1]);int lo=atoi(argv[2]),hi=atoi(argv[3]);
 T4 anchor=chartA(rel);U A0=span5(anchor);
 vector<T4>AA;
 for(U a=1;a<16;a++)for(U b=1;b<16;b++)if(a!=b)for(U c=1;c<16;c++)if(c!=a&&c!=b)for(U d=1;d<16;d++)if(d!=a&&d!=b&&d!=c){
   T4 t{a,b,c,d};if(__builtin_popcount(span5(t))!=8)continue;bool keep=true;
   if(rel)for(U h=1;h<16;h++)if(A0>>h&1){
    T4 q=t;for(U &x:q)if(!(A0>>x&1))x^=h;
    if(q<t){keep=false;break;}
   }
   if(keep)AA.push_back(t);
 }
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
 cout<<"SUMMARY rel "<<rel<<" Q "<<scope<<" charts "<<S.charts<<" prepass "<<S.passed<<" dfs "<<S.nodes<<" leaves "<<S.finish<<" lowtested "<<S.lowtested<<endl;
}
