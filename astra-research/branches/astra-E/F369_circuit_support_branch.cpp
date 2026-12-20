#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <unordered_set>
#include <chrono>
using namespace std;
constexpr int P=251,L=50,K=9;
using Mask=__uint128_t;
struct Hash{std::size_t operator()(Mask x)const{return uint64_t(x)^(uint64_t(x>>64)*13787848793156543929ULL);}};
using Masks=unordered_set<Mask,Hash>;
struct Sp { int n=0;array<int,K> piv{},idx{};array<array<int,L>,K> e{};};
int inv0[P],d,N,cap;
array<array<int,L>,128> col;
array<Mask,L> adj{};
array<Masks,K> visited,circuits;
long long counts[K]{},pruned=0;bool skipseen=false;
int pop(Mask x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
int low(Mask x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}
bool extend(Sp &V,int idx){
 auto x=col[idx];
 for(int k=0;k<V.n;k++){
   const int c=x[V.piv[k]];
   if(!c)continue;
   for(int j=V.piv[k];j<d;j++)x[j]=(x[j]+(P-c)*V.e[k][j])%P;
 }
 int row=0;while(row<d&&!x[row])row++;
 if(row==d)return false;
 const int i=inv0[x[row]];for(int j=row;j<d;j++)x[j]=x[j]*i%P;
 V.piv[V.n]=row;V.e[V.n]=x;V.idx[V.n]=idx;V.n++;return true;
}
bool is_circuit(Mask S){
 for(Mask V=S;V;V&=V-1){
    Mask Q=S^(Mask(1)<<low(V));Sp J;
    while(Q){int j=low(Q);Q&=Q-1;if(!extend(J,j))return false;}
 }
 return true;
}
void dfs(const Sp&J,Mask S,Mask eligible){
 const int t=J.n;counts[t]++;
 Mask add=eligible&~S,best=add;
 int c=pop(add);
 for(int i=0;i<d;i++){
    Mask k=adj[i]&S;
    if(k&&!(k&(k-1))){
      Mask L=adj[i]&add;int h=pop(L);
      if(h<c){c=h;best=L;if(!h){pruned++;return;}}
    }
 }
 for(Mask Q=best;Q;Q&=Q-1){
    int i=low(Q);Mask U=S|(Mask(1)<<i);
    if(!skipseen&&!visited[t+1].insert(U).second)continue;
    Sp K=J;
    if(extend(K,i)){if(t+1<cap)dfs(K,U,eligible);}
    else if(is_circuit(U))circuits[t+1].insert(U);
 }
}
int main(int argc,char**argv){
 cin>>cap>>N>>d;if(cap<2||cap>=K||d>L||N>127)return 1;
 skipseen=argc>1;
 for(int i=1;i<P;i++)for(int j=1;j<P;j++)if(i*j%P==1){inv0[i]=j;break;}
 for(int j=0;j<N;j++)for(int i=0;i<d;i++){cin>>col[j][i];if(col[j][i])adj[i]|=Mask(1)<<j;}
 for(int i=0;i<N;i++){Sp J;if(!extend(J,i))circuits[1].insert(Mask(1)<<i);
    else dfs(J,Mask(1)<<i,((Mask(1)<<N)-1)^((Mask(1)<<(i+1))-1));
    for(auto& L:visited)L.clear();
 }
 cout<<"{\"circuits\":[";
 bool first=true;for(int k=1;k<=cap;k++)for(Mask m:circuits[k]){
   if(!first)cout<<",";first=false;cout<<"[";
   for(Mask Q=m;Q;){int j=low(Q);Q&=Q-1;cout<<j<<(Q?",":"");}cout<<"]";
 }
 cout<<"],\"nodes\":[";
 for(int i=1;i<=cap;i++)cout<<counts[i]<<(i<cap?",":"");
 cout<<"],\"prunes\":"<<pruned<<"}\n";
}
