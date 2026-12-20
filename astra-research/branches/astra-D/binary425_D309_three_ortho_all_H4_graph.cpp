#define D295_LIBRARY
#include "binary425_D295_all_B4_unique_active_rays.cpp"
using std::vector;
using std::array;
struct T5 {
 vector<U>B;
 vector<int>R;
 int dup=-1;
};
const array<pair<int,int>,6> pp{{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
T5 lift(T4 x,int d){
 T5 O{{x.begin(),x.end()},{0,1,2,3},d};
 if(d>=0){auto [j,k]=pp[d];O.B.push_back(x[j]^x[k]);O.R.push_back(j);}
 return O;
}
struct E5{int i,j,k;int x,y;U a;};
struct Solve5 {
 T4 a{1,1,4,8};
 T5 P=lift(T4{1,2,4,8},0),Q,R;
 void init(U rel){a=chartA(rel);P=lift(T4{1,2,4,8},rel==3?0:rel==6?3:-1);}
 vector<E5>E;vector<int>chosen;
 vector<vector<int>> comps;
 array<U,8>D{},V{};
 uint64_t passed=0,subsets=0,accepted=0,leaves=0;
 int repeated[3]{0,0,0};
 bool usequota=true;
 Alg out;
 bool rank3(U *p,int d){
  for(int j=0;j<4;j++)if(!p[j])return false;
  for(int j=0;j<4;j++)for(int k=j+1;k<4;k++){
   if((p[j]==p[k])!=(d>=0&&pp[d]==pair<int,int>(j,k)))return false;
  }
  Physical T;for(int j=0;j<4;j++)T.insert(p[j]);return T.B.size()>=3;
 }
 bool leaf(){
  if(V[0]!=1||V[4]!=1||!rank3(V.data(),Q.dup)||!rank3(V.data()+4,R.dup))return false;
  ++leaves;Physical L;array<vector<LPair>,3>B;
  for(int h=0;h<3;h++)for(int j=0;j<4;j++){
   U u=h==0?a[j]:V[(h-1)*4+j];
   U v=h==0?P.B[j]:h==1?Q.B[j]:R.B[j];
   U z=pm(u,v);L.insert(z);B[h].push_back({u,v,z});
  }
  if(L.B.size()!=10)return false;
  vector<ABslot>G;
  array<Physical,3>H;
  for(int p:chosen){
   auto t=E[p];U z=pm(V[t.x],P.B[t.i]);
   if(!L.insert(z))return false;
   H[0].insert(pm(t.a,P.B[t.i]));H[1].insert(pm(V[t.x],Q.B[t.j]));H[2].insert(pm(V[t.y],R.B[t.k]));
   G.push_back(slot(LA(t.a,1)^LA(V[t.x],2),LB(Q.B[t.j],1)^LB(P.B[t.i],2)));
  }
  if(H[0].B.size()!=4||H[1].B.size()!=4||H[2].B.size()!=4)return false;
  cout<<"possible projected high basis (not a rank witness) low rank "<<10<<" target rank "<<L.B.size()<<endl;
  return true;
 }
 bool assign(int k){
  if(k==(int)comps.size())return leaf();
  const auto&C=comps[k];
  U forbid=0;for(int i:C)forbid|=1u<<D[i];
  for(U u=1;u<16;u++)if(!(forbid>>u&1)){
   bool ok=true;for(int i:C){V[i]=u^D[i];if((i==0||i==4)&&V[i]!=1)ok=false;}
   if(ok&&assign(k+1))return true;
  }
  return false;
 }
 bool quotient(){
  ++subsets;
  array<vector<pair<int,U>>,8>P;
  for(int c=0;c<2;c++){
   int m=c==0?Q.dup:R.dup;
   if(m<0)continue;auto [j,k]=pp[m];j+=4*c;k+=4*c;
   P[j].emplace_back(k,0);P[k].emplace_back(j,0);
  }
  for(int p:chosen){
   auto t=E[p];P[t.x].emplace_back(t.y,t.a);P[t.y].emplace_back(t.x,t.a);
  }
  comps.clear();array<bool,8> seen{};
  for(int i=0;i<8;i++)if(!seen[i]){
   comps.push_back({i});seen[i]=true;D[i]=0;auto &C=comps.back();
   for(size_t j=0;j<C.size();j++)for(auto [k,w]:P[C[j]]){
    U t=D[C[j]]^w;
    if(!seen[k]){seen[k]=true;D[k]=t;C.push_back(k);}
    else if(D[k]!=t)return false;
   }
  }
  // Equality/disequality for two members of one connected component
  // is already decided by their relative XOR offsets.
  for(const auto&C:comps)for(int j:C)for(int k:C)if(j<k&&j/4==k/4){
   int m=j<4?Q.dup:R.dup;
   if((D[j]==D[k])!=(m>=0&&pp[m]==pair<int,int>(j%4,k%4)))return false;
  }
  ++accepted;return assign(0);
 }
 bool dfs(size_t pos){
  if(chosen.size()==9)return quotient();
  for(size_t i=pos;i+9-chosen.size()<=E.size();i++){
   auto t=E[i];
   bool r0=P.dup>=0&&(t.i==4||t.i==pp[P.dup].first||t.i==pp[P.dup].second);
   auto dup=[](int d,int j){return d>=0&&(j==4||j==pp[d].first||j==pp[d].second);};
   bool r1=dup(Q.dup,t.j),r2=dup(R.dup,t.k);
   if(usequota&&((r0&&repeated[0]==3)||(r1&&repeated[1]==3)||(r2&&repeated[2]==3)))continue;
   repeated[0]+=r0;repeated[1]+=r1;repeated[2]+=r2;
   chosen.push_back(i);if(dfs(i+1))return true;chosen.pop_back();
   repeated[0]-=r0;repeated[1]-=r1;repeated[2]-=r2;
  }
  return false;
 }
 bool chart(const T5&B,const T5&C){
  E.clear();chosen.clear();Q=B;R=C;
  for(int i=0;i<(int)P.B.size();i++)for(int j=0;j<(int)Q.B.size();j++)for(int k=0;k<(int)R.B.size();k++)
   if((P.B[i]^Q.B[j])==R.B[k])E.push_back({i,j,k,Q.R[j],4+R.R[k],a[P.R[i]]});
  if(E.size()<9)return false;
  ++passed;return dfs(0);
 }
};
int main(int argc,char**argv){
 vector<pair<T4,U>> bases;
 for(U i=1;i<2;i++)for(U j=i+1;j<32;j++)for(U k=j+1;k<32;k++)for(U l=k+1;l<32;l++){
  T4 t{i,j,k,l};U s=span5(t);if(__builtin_popcount(s)==16&&s!=65535)bases.emplace_back(t,s);
 }
 int start=atoi(argv[1]),stop=atoi(argv[2]),mode=-1;U rel=atoi(argv[3]);
 auto G=group(rel);erase_if(G,[](const auto&g){return g[1]!=1;});
 Solve5 S;S.init(rel);if(argc>4)S.usequota=atoi(argv[4])!=0;int scope=0,skip=0;
 for(auto [b,u]:bases){
  bool keep=true;
  for(auto &g:G){
   T4 t{g[b[0]],g[b[1]],g[b[2]],g[b[3]]};sort(t.begin(),t.end());
   if(t<b){keep=false;break;}
  }
  if(!keep)continue;
  const int ID=scope++;if(ID<start||ID>=stop)continue;
  for(int bdup=-1;bdup<6;bdup++){
   if(mode>=0&&((mode/2)!=int(bdup>=0)))continue;
   T5 B=lift(b,bdup);
   array<int,32> f{};
   for(U p:S.P.B)for(U t:B.B)if(p^t)f[p^t]++;
   auto f0=f;sort(f0.begin(),f0.end(),greater<int>());
   if(f0[0]+f0[1]+f0[2]+f0[3]+f0[4]<9){++skip;continue;}
   for(auto [c,v]:bases)if(v!=u){
    int n=f[c[0]]+f[c[1]]+f[c[2]]+f[c[3]];
    if(n>=9&&(mode<0||!(mode&1))){
     if(S.chart(B,lift(c,-1)))goto HIT;
    }
    if(mode<0||(mode&1))for(int rdup=0;rdup<6;rdup++){
     auto [j,k]=pp[rdup];
     if(n+f[c[j]^c[k]]<9)continue;
     if(S.chart(B,lift(c,rdup)))goto HIT;
    }
   }
  }
  if(ID%100==99)cout<<"progress "<<ID+1<<" charts "<<S.passed<<" subsets "<<S.subsets<<" accepted "<<S.accepted<<" rank tests "<<S.leaves<<endl;
 }
 cout<<"SUMMARY range "<<start<<' '<<stop<<" mode "<<mode<<" quota "<<S.usequota<<" gauge "<<G.size()<<" Q "<<scope<<" easy "<<skip<<" charts "<<S.passed<<" subsets "<<S.subsets<<" XOR consistent "<<S.accepted<<" rank tests "<<S.leaves<<endl;
 return 0;
 HIT:
 cout<<"SURVIVOR rel "<<rel<<" chosen";for(int i:S.chosen){auto t=S.E[i];cout<<' '<<t.i<<':'<<t.j<<':'<<t.k;}cout<<endl;
 for(auto t:S.out)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
}
