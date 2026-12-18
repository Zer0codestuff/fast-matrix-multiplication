#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <tuple>
using namespace std;
using u=uint64_t;
struct B {
 array<u,64>R{};int rank=0;
 bool push(u x){while(x){int k=63-__builtin_clzll(x);if(!R[k]){R[k]=x;rank++;return true;}x^=R[k];}return false;}
 bool has(u x)const{while(x){int k=63-__builtin_clzll(x);if(!R[k])return false;x^=R[k];}return true;}
};
struct CL {u q;vector<pair<u,int>>D;};
struct D2 {int a,b,c;};
u c2(u q, const vector<int>&I){u v=0;for(size_t i=0;i<I.size();i++)v|=((q>>I[i])&1ull)<<i;return v;}
vector<int> bits(u x){vector<int>I;while(x){int j=__builtin_ctzll(x);I.push_back(j);x^=1ull<<j;}return I;}
int main(int argc,char**argv){
 int d,n,k,nt,nl,maxw;
 if(!(cin>>d>>n>>k>>nt>>nl>>maxw))return 1;
 vector<u>V(n),T(nt),F(nl);
 vector<int>N(k);
 for(auto& x:V)cin>>x;
 for(auto& x:T)cin>>x;
 for(auto& x:N)cin>>x;
 for(auto& x:F)cin>>x;
 array<pair<u,u>,64> P{};
 for(int i=0;i<k;i++){
  u x=V[N[i]],y=1ull<<i;
  while(x){int f=63-__builtin_clzll(x);auto z=P[f];if(!z.first){P[f]={x,y};break;}x^=z.first;y^=z.second;}
  if(!x)return 2;
 }
 auto quot=[&](u x){u y=0,r=0;while(x){int f=63-__builtin_clzll(x);const auto z=P[f];if(!z.first){r|=1ull<<f;x^=1ull<<f;}else{x^=z.first;y^=z.second;}}return pair<u,u>(r,y);};
 vector<u>Target;for(u t:T){auto [r,v]=quot(t);if(r)return 3;Target.push_back(v);}
 vector<CL>G;unordered_map<u,int> ids;
 for(int i=0;i<n;i++){
   auto [u,v]=quot(V[i]);
   if(!ids.count(u)){ids[u]=int(G.size());G.push_back({u,{}});}
   G[ids[u]].D.push_back({v,i});
 }
 int gid=ids.at(0);auto& OG=G[gid];
 vector<D2>Q;
 for(int a=0;a<(int)G.size();a++)if(a!=gid)for(int b=a+1;b<(int)G.size();b++)if(b!=gid){
   u q=G[a].q^G[b].q;auto it=ids.find(q);int c=it==ids.end()?-1:it->second;
   if(c!=-1&&c<b)continue;
   Q.push_back({a,b,c});
 }
 size_t pairs=0,tries=0,moves=0;
 const int cap=argc>1?atoi(argv[1]):100;
 for(size_t iu=0;iu<F.size();iu++)for(size_t iv=iu+1;iv<F.size();iv++){
  u a=F[iu],b=F[iv],m=a|b,ab=a^b;
  if(__builtin_popcountll(m)>maxw||a==b||ab==0)continue;
  if(binary_search(F.begin(),F.end(),ab)&&ab<b)continue;
  pairs++;
  for(u r:Target)if(__builtin_parityll(a&r)||__builtin_parityll(b&r))return 4;
  vector<int>I=bits(m);int s=I.size();
  B B0;vector<int>N0;
  for(auto [v,j]:OG.D)if(!__builtin_parityll(a&v)&&!__builtin_parityll(b&v)){
    if(B0.push(c2(v,I)))N0.push_back(j);
  }
  vector<u>R0;for(u v:Target){u r=c2(v,I);if(r&&find(R0.begin(),R0.end(),r)==R0.end())R0.push_back(r);}
  struct CG {array<vector<pair<u,int>>,4> L;};
  vector<CG>W(G.size());
  for(int j=0;j<int(G.size());j++)if(j!=gid)for(auto [v,j0]:G[j].D){
     int q=__builtin_parityll(a&v)|(__builtin_parityll(b&v)<<1);
     W[j].L[q].push_back({c2(v,I),j0});
  }
  B R1=B0;for(u r:R0)R1.push(r);
  int miss=R1.rank-B0.rank;
  auto print=[&](const vector<int>&N1,int mark,int j0,int j1){
    cout<<"res "<<mark<<' '<<a<<' '<<b<<' '<<j0<<' '<<j1<<' '<<k-s+N0.size()+N1.size();
    for(int i=0;i<k;i++)if(!(m>>i&1))cout<<' '<<N[i];
    for(int j:N0)cout<<' '<<j;
    for(int j:N1)cout<<' '<<j;cout<<endl;
  };
  if(!miss){print({},1,-1,-1);return 0;}
  for(auto Z:Q)for(int j=0;j<4;j++)for(int l=0;l<4;l++){
    const auto&X=W[Z.a].L[j];const auto&Y=W[Z.b].L[l];
    const vector<pair<u,int>> empty={};
    const auto&BZ=Z.c<0?empty:W[Z.c].L[j^l];
    int available=int(X.size()+Y.size()+BZ.size());
    if(available<miss+2)continue;
    if((!X.size())+(!Y.size())+(!BZ.size())>=2)continue;
    B K=B0;vector<int>N1;
    auto add=[&](const vector<pair<u,int>>&S,u tag){for(auto [u,v]:S)if(K.push(u|tag))N1.push_back(v);};
    add(X,1ull<<s);add(Y,2ull<<s);add(BZ,3ull<<s);tries++;
    bool found=true;for(u r:R0)if(!K.has(r)){found=false;break;}
    if(!found)continue;
    if(K.rank<s){print(N1,1,Z.a,Z.b);return 0;}
    ++moves;if(moves<=cap)print(N1,0,Z.a,Z.b);
  }
 }
 cerr<<"pairs "<<pairs<<" trials "<<tries<<" moves "<<moves<<endl;
}
