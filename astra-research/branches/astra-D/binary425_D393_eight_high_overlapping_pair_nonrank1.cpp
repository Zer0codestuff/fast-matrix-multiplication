#define D367_LIBRARY
#include "binary425_D367_d19_w8_one_orthogonal_from_rank33.cpp"
#define D295_LIBRARY
#define D369_EXTERNAL_D282
#include "binary425_D295_all_B4_unique_active_rays.cpp"
struct RH{Rect R;U U0,U1;};
struct State369{Physical F,E,K,P,Q;};
struct Search369{
 TS T;
 vector<RH>H;
 vector<Physical>Suf;
 Alg O;
 Probe P;
 set<Key>seen;
 uint64_t charts=0,pre=0,nodes=0,leaves=0,models=0;
 bool test(const TS&L){
  if(!seen.insert(canon(L)).second)return false;
  ++models;
  LPair X{};int xx=0,yy=0;
  for(auto t:universe){U z=0,w=0;if(!L[2].coord(t.x,z))continue;if(L[0].coord(t.x,w))++yy;w=0;if(L[1].coord(t.x,w)){++xx;X=t;}}
  return xx==1&&yy==0&&P.run(L,0,X,O);
 }
 bool final(const State369&S){
  if(S.P.B.size()!=4||S.Q.B.size()!=4||(S.K.B.size()!=4&&S.K.B.size()!=5))return false;
  if(int(S.K.B.size())-int(S.F.B.size())+7!=0)return false;
  ++leaves;return false;
  /* The generic geometry is the output; do not assert a one-orthogonal witness. */
  TS L=T;L[2]=S.K;
  int x=0,y=0;
  for(auto t:universe){U z=0,w=0;if(!L[2].coord(t.x,z))continue;if(L[0].coord(t.x,w))++y;w=0;if(L[1].coord(t.x,w))++x;}
  if(x!=0||y!=1)return false;
  if(S.K.B.size()==5)return test(L);
  // The actual third palette may have one extra rank-one atom, not in span(all already enforced dyads).
  set<U>seen_pad;
  for(auto r:universe){if(!S.E.rem(r.x)||!seen_pad.insert(L[2].rem(r.x)).second)continue;TS J=L;assert(J[2].insert(r.x));if(test(J))return true;}
  return false;
 }
 bool dfs(int lo,int d,const State369&S){
  ++nodes;
  if(d==8)return final(S);
  auto Z=S.E;for(U u:Suf[lo].B)Z.insert(u);if(Z.B.size()<S.E.B.size()+8-d)return false;
  if(S.P.B.size()+8-d<4||S.Q.B.size()+8-d<4||S.K.B.size()+8-d<4)return false;
  for(int j=lo;j+8-d<=int(H.size());j++){
   const auto&h=H[j];auto A=S;
   if(!A.E.insert(h.R.z))continue;
   if(A.K.insert(h.R.x[2])){
    if(A.K.B.size()>5)continue;
    if(A.F.insert(h.R.x[2])){if(A.F.B.size()>12||!A.E.insert(h.R.x[2]))continue;}
    if(A.K.B.size()+7-A.F.B.size()>0)continue;
   }
   A.P.insert(h.U0);A.Q.insert(h.U1);
   if(dfs(j+1,d+1,A))return true;
  }
  return false;
 }
 bool chart(T4 a,T4 b,T4 c,T4 f){
  ++charts;
  T={};Physical N;
  for(int k=0;k<4;k++){
   const U p=pm(a[k],b[k]),q=pm(c[k],f[k]);N.insert(p);N.insert(q);assert(T[0].insert(p)&&T[1].insert(q));
  }
  if(N.B.size()!=7)return false;
  auto tags=[](const T4&a,const T4&b){vector<LPair>R;for(U v=1;v<16;v++){
   U i=a[low(v)],j=0;bool ok=true;
   for(U q=v;q;q&=q-1){const int k=low(q);if(a[k]!=i){ok=false;break;}j^=b[k];}
   if(ok)R.push_back({i,j,pm(i,j)});
  }return R;};
  H.clear();Physical X=N,U0,U1;auto V=tags(a,b),W=tags(c,f);
  for(auto x:V)for(auto y:W)if(x.x==y.x)return false; // rank-one marked intersection already D371
  for(auto p:V)for(auto q:W)if(p.a!=q.a&&p.b!=q.b){
   U z=pm(p.a,q.b), w=pm(p.a^q.a,p.b^q.b);if(!N.rem(z))continue;
   H.push_back({{p.a,p.b,q.a,q.b,{p.x,q.x,w},z},p.x,q.x});X.insert(z);U0.insert(p.x);U1.insert(q.x);
  }
  if(H.size()<8||X.B.size()<15||U0.B.size()<4||U1.B.size()<4)return false;++pre;
  Suf.assign(H.size()+1,{});for(int i=int(H.size())-1;i>=0;i--){Suf[i]=Suf[i+1];Suf[i].insert(H[i].R.z);}
  return dfs(0,0,{N,N,{},{},{}});
 }
};
int main(int argc,char**argv){
 unsigned rel=stoi(argv[1]);int lo=stoi(argv[2]),hi=stoi(argv[3]);
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 vector<T4> AA,BB;
 for(U a=1;a<16;a++)for(U b=1;b<16;b++)for(U c=1;c<16;c++)for(U d=1;d<16;d++){
  Physical H;for(U x:{a,b,c,d})H.insert(x);if(H.B.size()>=3)AA.push_back({a,b,c,d});
 }
 for(U a=1;a<32;a++)for(U b=a+1;b<32;b++)for(U c=b+1;c<32;c++)for(U d=c+1;d<32;d++){
  T4 t{a,b,c,d};U u=span5(t);if(__builtin_popcount(u)==16&&u!=65535)BB.push_back(t);
 }
 if(rel){
  Physical H;for(U u:chartA(rel))H.insert(u);assert(H.B.size()==3);
  vector<U>D;for(U z=0;z<16;z++)if(!H.rem(z))D.push_back(z);assert(D.size()==8);
  erase_if(AA,[&](const T4&a){for(U z:D){auto b=a;for(auto& u:b)if(H.rem(u))u^=z;if(b<a)return true;}return false;});
 }
 auto G=group(rel);Search369 S;int scope=0;
 for(auto b:BB){bool ok=true;
  for(const auto&g:G){T4 t{g[b[0]],g[b[1]],g[b[2]],g[b[3]]};sort(t.begin(),t.end());if(t<b){ok=false;break;}}
  if(!ok)continue;
  int j=scope++;if(j<lo||j>=hi)continue;
  for(auto a:AA)if(S.chart(chartA(rel),{1,2,4,8},a,b)){
   cout<<"SUCCESS rel "<<rel<<" chart "<<j<<" rank "<<S.O.size()<<endl;for(auto u:S.O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';return 0;
  }
  if(j%10==9)cout<<"progress "<<j+1<<" charts "<<S.charts<<" pre "<<S.pre<<" nodes "<<S.nodes<<" leaves "<<S.leaves<<" models "<<S.models<<" cuts "<<S.P.sign<<endl;
 }
 cout<<"SUMMARY rel "<<rel<<" range "<<lo<<' '<<hi<<" scope "<<scope<<" charts "<<S.charts<<" pre "<<S.pre<<" nodes "<<S.nodes<<" leaves "<<S.leaves<<" models "<<S.models<<" cuts "<<S.P.sign<<" pass "<<S.P.pass<<endl;
}
