#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Key{U a=0,b=0;bool operator==(const Key&q)const{return a==q.a&&b==q.b;}};
struct H{size_t operator()(const Key&k)const{return(k.a*1469598103934665603ULL)^(k.b*1099511628211ULL);}};
constexpr int P=31;
int main(){
 int d,n;cin>>d>>n;assert(d<=24&&n<=63);vector<array<int,24>>A(n);
 for(int i=0;i<n;i++)for(int j=0;j<d;j++){int t;cin>>t;A[i][j]=(t%P+P)%P;}
 array<int,P>inv{};for(int u=1;u<P;u++)for(int j=1;j<P;j++)if(u*j%P==1)inv[u]=j;
 auto key0=[&](array<int,24> X){Key K;int a=0;for(int j=0;j<d;j++)if(X[j]){a=inv[X[j]];break;}
    if(!a)return K;for(int j=0;j<d;j++){U w=X[j]*a%P;if(j<12)K.a|=w<<(5*j);else K.b|=w<<(5*(j-12));}return K;};
 map<int,set<U>>W;auto log=[&](U q){int k=__builtin_popcountll(q);if(k>=3)W[k].insert(q);};
 unordered_map<Key,vector<U>,H>M;
 auto put=[&](Key k,U w){auto& m=M[k];for(U u:m)log(u|w);if(find(m.begin(),m.end(),w)==m.end())m.push_back(w);};
 for(int i=0;i<n;i++)put(key0(A[i]),1ULL<<i);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int a=1;a<P;a++){
   array<int,24>X;for(int z=0;z<d;z++)X[z]=(A[i][z]+a*A[j][z])%P;
   put(key0(X),(1ULL<<i)|(1ULL<<j));
 }
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int a=1;a<P;a++)for(int b=1;b<P;b++){
   array<int,24>X;for(int z=0;z<d;z++)X[z]=(A[i][z]+a*A[j][z]+b*A[k][z])%P;
   auto f=M.find(key0(X));if(f==M.end())continue;
   U w=(1ULL<<i)|(1ULL<<j)|(1ULL<<k);for(U v:f->second)log(v|w);
 }
 for(auto&[c,U0]:W)for(U v:U0){
   bool minimal=true;for(int j=3;j<c&&minimal;j++)for(U s:W[j])if((v&s)==s){minimal=false;break;}if(!minimal)continue;
   for(int i=0;i<n;i++)if(v&(1ULL<<i))cout<<i<<" ";cout<<"\n";
 }
}
