#define D367_LIBRARY
#include "binary425_D367_d19_w8_one_orthogonal_from_rank33.cpp"
#define D295_LIBRARY
#define D369_EXTERNAL_D282
#include "binary425_D295_all_B4_unique_active_rays.cpp"
#include <unordered_map>
struct RH{Rect R;U U0,U1;};
struct State369{Physical F,E,K,P,Q;};
struct Search369{
 TS T;
 vector<RH>H;
 vector<Physical>Suf;
 Alg O;
 Probe P;
 set<Key>seen;
 uint64_t charts=0,pre=0,nodes=0,leaves=0,models=0,circuits=0;
 vector<uint8_t> taken;
 bool test(const TS&L){
  if(!seen.insert(canon(L)).second)return false;
  ++models;
  LPair X{};int xx=0,yy=0;
  for(auto t:universe){U z=0,w=0;if(!L[2].coord(t.x,z))continue;if(L[0].coord(t.x,w))++yy;w=0;if(L[1].coord(t.x,w)){++xx;X=t;}}
  return xx==1&&yy==0&&P.run(L,0,X,O);
 }
 bool final(const State369&S){
  if(S.P.B.size()!=4||S.Q.B.size()!=4||(S.K.B.size()!=4&&S.K.B.size()!=5))return false;
  if(int(S.K.B.size())-int(S.F.B.size())+8!=1)return false;
  ++leaves;TS L=T;L[2]=S.K;
  int x=0,y=0;
  for(auto t:universe){U z=0,w=0;if(!L[2].coord(t.x,z))continue;if(L[0].coord(t.x,w))++y;w=0;if(L[1].coord(t.x,w))++x;}
  if(x!=0||y!=1)return false;
  if(S.K.B.size()==5)return test(L);
  // The actual third palette may have one extra rank-one atom, not in span(all already enforced dyads).
  set<U>seen_pad;
  for(auto r:universe){if(!S.E.rem(r.x)||!seen_pad.insert(L[2].rem(r.x)).second)continue;TS J=L;assert(J[2].insert(r.x));if(test(J))return true;}
  return false;
 }
 bool push(int j,State369&A){
  const auto&h=H[j];
  if(!A.E.insert(h.R.z))return false;
  if(A.K.insert(h.R.x[2])){
   if(A.K.B.size()>5)return false;
   if(A.F.insert(h.R.x[2])){if(A.F.B.size()>12||!A.E.insert(h.R.x[2]))return false;}
   if(A.K.B.size()+8-A.F.B.size()>1)return false;
  }
  A.P.insert(h.U0);A.Q.insert(h.U1);return true;
 }
 bool dfs(int lo,int d,const State369&S){
  ++nodes;
  if(d==8)return final(S);
  auto Z=S.E;for(U u:Suf[lo].B)Z.insert(u);if(Z.B.size()<S.E.B.size()+8-d)return false;
  if(S.P.B.size()+8-d<4||S.Q.B.size()+8-d<4||S.K.B.size()+8-d<4)return false;
  for(int j=lo;j+8-d<=int(H.size());j++)if(!taken[j]){
   auto A=S;if(!push(j,A))continue;
   if(dfs(j+1,d+1,A))return true;
  }
  return false;
 }
 struct W{U raw=0,q=0;vector<int>High;};
 vector<W> W0;
 bool pick(const vector<int>&C,size_t d,const State369&S){
  if(d==C.size()){
    assert(S.K.B.size()+8-S.F.B.size()==1);
    return dfs(0,int(C.size()),S);
  }
  for(int i:W0[C[d]].High){auto A=S;if(!push(i,A))continue;taken[i]=1;bool out=pick(C,d+1,A);taken[i]=0;if(out)return true;}
  return false;
 }
 bool circuit(vector<int>C,const State369&Z){
  Physical Q;U raw=0;
  for(int i:C){Q.insert(W0[i].q);raw^=W0[i].raw;}
  if(!raw||Q.B.size()+1!=C.size())return false;
  ++circuits;
  return pick(C,0,Z);
 }
 bool solve(Physical N){
  taken.assign(H.size(),0);W0.clear();
  const State369 Z{N,N,{},{},{}};
  unordered_map<U,int>raw;
  for(int i=0;i<int(H.size());i++){
   U t=H[i].R.x[2];auto [it,new0]=raw.try_emplace(t,int(W0.size()));
   if(new0)W0.push_back({t,N.rem(t),{}});W0[it->second].High.push_back(i);
  }
  unordered_map<U,vector<int>>one;
  for(int i=0;i<int(W0.size());i++){
   one[W0[i].q].push_back(i);
   if(!W0[i].q&&circuit({i},Z))return true;
  }
  using P=pair<int,int>;unordered_map<U,vector<P>>two;
  for(int i=0;i<int(W0.size());i++)if(W0[i].q)for(int j=i+1;j<int(W0.size());j++)if(W0[j].q){
   U s=W0[i].q^W0[j].q;
   if(!s){if(circuit({i,j},Z))return true;continue;}
   auto f=one.find(s);if(f!=one.end())for(int k:f->second)if(k>j&&circuit({i,j,k},Z))return true;
   two[s].emplace_back(i,j);
  }
  for(const auto &[z,P]:two)for(size_t i=0;i<P.size();i++)for(size_t j=i+1;j<P.size();j++)if(P[j].first>P[i].second&&circuit({P[i].first,P[i].second,P[j].first,P[j].second},Z))return true;
  for(int i=0;i<int(W0.size());i++)if(W0[i].q)for(int j=i+1;j<int(W0.size());j++)if(W0[j].q&&W0[i].q!=W0[j].q)for(int k=j+1;k<int(W0.size());k++)if(W0[k].q&&W0[k].q!=W0[i].q&&W0[k].q!=W0[j].q){
   U s=W0[i].q^W0[j].q^W0[k].q;if(!s)continue;
   auto f=two.find(s);if(f!=two.end())for(auto [a,b]:f->second)if(b<i&&circuit({a,b,i,j,k},Z))return true;
  }
  return false;
 }
 bool chart(T4 a,T4 b,T4 c,T4 f){
  ++charts;
  T={};Physical N;
  for(int k=0;k<4;k++){
   const U p=pm(a[k],b[k]),q=pm(c[k],f[k]);if(!N.insert(p)||!N.insert(q))return false;assert(T[0].insert(p)&&T[1].insert(q));
  }
  auto tags=[](const T4&a,const T4&b){vector<LPair>R;for(U v=1;v<16;v++){
   U i=a[low(v)],j=0;bool ok=true;
   for(U q=v;q;q&=q-1){const int k=low(q);if(a[k]!=i){ok=false;break;}j^=b[k];}
   if(ok)R.push_back({i,j,pm(i,j)});
  }return R;};
  H.clear();Physical X=N,U0,U1;
  for(auto p:tags(a,b))for(auto q:tags(c,f))if(p.a!=q.a&&p.b!=q.b){
   U z=pm(p.a,q.b), w=pm(p.a^q.a,p.b^q.b);if(!N.rem(z))continue;
   H.push_back({{p.a,p.b,q.a,q.b,{p.x,q.x,w},z},p.x,q.x});X.insert(z);U0.insert(p.x);U1.insert(q.x);
  }
  if(H.size()<8||X.B.size()<16||U0.B.size()<4||U1.B.size()<4)return false;++pre;
  Suf.assign(H.size()+1,{});for(int i=int(H.size())-1;i>=0;i--){Suf[i]=Suf[i+1];Suf[i].insert(H[i].R.z);}
  return solve(N);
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
  if(j%10==9)cout<<"progress "<<j+1<<" charts "<<S.charts<<" pre "<<S.pre<<" nodes "<<S.nodes<<" circuits "<<S.circuits<<" leaves "<<S.leaves<<" models "<<S.models<<" cuts "<<S.P.sign<<endl;
 }
 cout<<"SUMMARY rel "<<rel<<" range "<<lo<<' '<<hi<<" scope "<<scope<<" charts "<<S.charts<<" pre "<<S.pre<<" nodes "<<S.nodes<<" circuits "<<S.circuits<<" leaves "<<S.leaves<<" models "<<S.models<<" cuts "<<S.P.sign<<" pass "<<S.P.pass<<endl;
}
