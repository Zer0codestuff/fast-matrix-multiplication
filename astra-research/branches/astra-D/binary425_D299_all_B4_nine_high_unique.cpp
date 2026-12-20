#define D282_LIBRARY
#include "binary425_D282_two_mixed_seed_completion_search.cpp"
using std::array;
using std::vector;
using T4=array<U,4>;

bool lift33_to32(const array<vector<LPair>,3>&Q,const vector<ABslot>&H,Alg&O){
 vector<array<U,2>>AB;
 U P[3]{3,5,1};
 auto push=[&](U a,U b,U W){for(U p=1;p<4;p++)for(U q=1;q<4;q++){
    U z=(p&1?q:0)^((p&2?q:0)<<2);if(z==W)AB.push_back({LA(a,p),LB(b,q)});
 }};
 for(int h=0;h<3;h++){
   Physical L;
   for(auto [a,b,x]:Q[h])if(L.insert(x))for(U W:{P[h],P[h]^9u})push(a,b,W);
 }
 for(auto [a,b,x,z]:H)AB.push_back({a,b});
 assert(AB.size()==33);
 E EV;int j=0;
 for(auto ab:AB){
   size_t n=EV.Q.size();
   EV.add(dy(ab[0],ab[1],10),1ull<<j);
   if(EV.Q.size()>n){++j;O.push_back({ab[0],ab[1],0});}
 }
 assert(EV.Q.size()==32&&O.size()==32);
 for(int a=0;a<4;a++)for(int b=0;b<5;b++){
   V Z;for(int k=0;k<2;k++)Z.set((2*a+k)*10+5*k+b);
   B x=0;assert(EV.solve(Z,x));
   for(B u=x;u;u&=u-1)O[low(u)][2]|=1u<<(4*b+a);
 }
 assert(replay(O));return true;
}

U span5(T4 t){
 U z=1;
 for(U x:t){U a=z;for(U y=a;y;y&=y-1)z|=1u<<(low(y)^x);}
 return z;
}
T4 chartA(U x){
 T4 a{1,2,4,8};if(x){U p=31-__builtin_clz(x);a[p]=x^(1u<<p);}return a;
}
vector<array<U,32>> group(U rel){
 vector<array<U,32>>G;
 T4 p{0,1,2,3};
 do{
  U z=0;for(int i=0;i<4;i++)if(rel>>i&1)z|=1u<<p[i];
  if(z!=rel)continue;
  for(U ext=16;ext<32;ext++){
   array<U,32>g{};
   for(U x=0;x<32;x++){
    g[x]=(x>>4&1)?ext:0;
    for(int i=0;i<4;i++)if(x>>i&1)g[x]^=1u<<p[i];
   }
   G.push_back(g);
  }
 }while(next_permutation(p.begin(),p.end()));
 return G;
}
struct E4{int i,j,k;};
struct Solve{
 U rel;
 T4 a,b,c;
 vector<E4>e;
 vector<int>pick;
 vector<array<pair<int,U>,8>>H;
 vector<vector<int>> comps;
 array<U,8>D{},V{};
 uint64_t ranktests=0,nchart=0,nedge=0,nact=0;
 Alg out;
 bool rank3(U *a){
  if(!a[0]||!a[1]||!a[2]||!a[3])return false;
  vector<U>v{a,a+4};
  sort(v.begin(),v.end());
  if(adjacent_find(v.begin(),v.end())!=v.end())return false;
  Physical T;for(U x:v)T.insert(x);return T.B.size()>=3;
 }
 bool leaf(){
  if(!rank3(V.data())||!rank3(V.data()+4))return false;
  ++ranktests;
  Physical L;array<vector<LPair>,3>B;
  for(int h=0;h<3;h++)for(int j=0;j<4;j++){
   U u=h==0?a[j]:V[(h-1)*4+j];
   U v=h==0?(1u<<j):h==1?b[j]:c[j];
   U z=pm(u,v);L.insert(z);B[h].push_back({u,v,z});
  }
  if(L.B.size()!=11)return false;
  vector<ABslot>Q;
  for(auto p:pick){
   const auto E=e[p];U z=pm(V[E.j],1u<<E.i);
   if(!L.insert(z))return false;
   Q.push_back(slot(LA(a[E.i],1)^LA(V[E.j],2),LB(b[E.j],1)^LB(1u<<E.i,2)));
  }
  return lift33_to32(B,Q,out);
 }
 bool assign(int k){
  if(k==(int)comps.size())return leaf();
  const auto&C=comps[k];
  U forbid=0;for(int i:C)forbid|=1u<<D[i];
  for(U u=1;u<16;u++)if(!(forbid>>u&1)){
   for(int i:C)V[i]=u^D[i];
   if(assign(k+1))return true;
  }
  return false;
 }
 bool quotient(){
  ++nedge;
  array<vector<pair<int,U>>,8>P;
  for(int p:pick){
   auto [i,j,k]=e[p];
   P[j].emplace_back(4+k,a[i]);P[4+k].emplace_back(j,a[i]);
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
  ++nact;
  return assign(0);
 }
 bool dfs(size_t pos){
  if(pick.size()==9)return quotient();
  for(size_t i=pos;i+9-pick.size()<=e.size();i++){
   pick.push_back(i);if(dfs(i+1))return true;pick.pop_back();
  }
  return false;
 }
 bool chart(T4 B,T4 C){
  e.clear();pick.clear();b=B;c=C;
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)
   if(((1u<<i)^b[j])==c[k])e.push_back({i,j,k});
  if(e.size()<9)return false;assert(e.size()<=10);
  ++nchart;
  return dfs(0);
 }
};
#ifndef D295_LIBRARY
int main(int argc,char**argv){
 vector<pair<T4,U>> bases;
 for(U i=1;i<32;i++)for(U j=i+1;j<32;j++)for(U k=j+1;k<32;k++)for(U l=k+1;l<32;l++){
  T4 t{i,j,k,l};U s=span5(t);if(__builtin_popcount(s)==16&&s!=65535)bases.emplace_back(t,s);
 }
 assert(bases.size()==25200);
 int only=atoi(argv[1]);
 for(U rel:{0u,7u,15u}){
  if(only>=0&&rel!=U(only))continue;
  Solve S;S.rel=rel;S.a=chartA(rel);auto G=group(rel);int scope=0,skip=0;
  for(auto [b,u]:bases){
   bool keep=true;
   for(auto &g:G){
    T4 t{g[b[0]],g[b[1]],g[b[2]],g[b[3]]};sort(t.begin(),t.end());
    if(t<b){keep=false;break;}
   }
   if(!keep)continue;++scope;
   array<int,32> f{};
   for(U p:{1u,2u,4u,8u})for(U t:b)if(p^t)f[p^t]++;
   auto f0=f;sort(f0.begin(),f0.end(),greater<int>());
   if(f0[0]+f0[1]+f0[2]+f0[3]<9){++skip;continue;}
   for(auto [c,v]:bases)if(v!=u){
    if(f[c[0]]+f[c[1]]+f[c[2]]+f[c[3]]<9)continue;
    if(S.chart(b,c)){
     cout<<"SUCCESS rel "<<rel<<" rank "<<S.out.size()<<endl;
     for(auto t:S.out)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
    }
   }
  }
  cout<<"SUMMARY rel "<<rel<<" gauge "<<G.size()<<" Q "<<scope<<" easy "<<skip<<" charts "<<S.nchart<<" edge subsets "<<S.nedge<<" XOR consistent "<<S.nact<<" rank tests "<<S.ranktests<<endl;
 }
}
#endif
