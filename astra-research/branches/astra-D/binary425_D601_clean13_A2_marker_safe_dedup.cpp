#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;using U=uint32_t;
using K=array<U,7>;
struct Hash{size_t operator()(const K&x)const{uint64_t t=0xcbf29ce484222325ULL;for(U u:x)t=(t^u)*0x100000001b3ULL;return t;}};
using Marks=array<U,5>;
struct Iso{array<U,8>A{};array<U,32>B{};};
using Pair=array<Marks,8>; // source active order and inactive dimensions are explicitly marked
struct Plan{vector<Iso>T;array<U,12>ID{};int id=0;};
vector<array<U,8>> G;
void setup(){
 for(U a=1;a<8;a++)for(U b=1;b<8;b++)if(a!=b)for(U c=1;c<8;c++)if(c!=a&&c!=b&&c!=(a^b)){
  array<U,8>F{};for(U j=1;j<8;j++)F[j]=(j&1?a:0)^(j&2?b:0)^(j&4?c:0);G.push_back(F);
 }assert(G.size()==168);
}
using Shape=array<U,13>;
map<Shape,Plan>Plans;
map<Shape,int>IDs;
vector<unordered_set<K,Hash>>Seen;
Plan&plan(const Shape&S){
 auto [it,new0]=Plans.try_emplace(S);if(!new0)return it->second;
 Shape best{};best.fill(~0u);
 vector<pair<array<U,8>,array<U,5>>>Q;
 for(auto &A:G){
   Shape H{};array<U,5>N{};
   for(U j=0;j<5;j++)N[j]=A[S[j]];
   sort(N.begin(),N.end());for(U j=0;j<5;j++)H[j]=N[j];
   for(U a=1;a<8;a++)H[-(int)0+5+A[a]]=S[5+a];
   if(H<best){Q.clear();best=H;}if(H==best)Q.push_back({A,N});
 }
 auto [jt,created]=IDs.emplace(best,IDs.size());if(created)Seen.emplace_back();
 it->second.id=jt->second;
 for(auto &[A,N]:Q){
   array<U,5>P{0,1,2,3,4};
   do{
    bool ok=true;for(U j=0;j<5;j++)if(A[S[j]]!=N[P[j]]){ok=false;break;}if(!ok)continue;
    Iso R;R.A=A;
    for(U b=1;b<32;b++)R.B[b]=R.B[b&(b-1)]^(1u<<P[__builtin_ctz(b)]);
    it->second.T.push_back(R);
   }while(next_permutation(P.begin(),P.end()));
 }
 assert(it->second.T.size());return it->second;
}
U sum(U m,U v){U z=m;for(U u=m;u;u&=u-1)z|=1u<<(__builtin_ctz(u)^v);return z;}
int main(){
 setup();string l;uint64_t raw=0,unique=0;
 uint64_t groupcount=0;
 while(getline(cin,l))if(l.starts_with("PASS ")){
  ++raw;const char*s=l.c_str()+5;array<U,11>a{},b{};
  for(U j=0;j<11;j++)for(U *x:{&a[j],&b[j]}){
   U v=0;while(*s==' ')++s;while(*s>='0'&&*s<='9'){v=v*10+(*s-'0');++s;}assert(v);*x=v;
  }
  Shape S{};array<U,8>M{};M.fill(1);
  for(U j=0;j<5;j++){assert(b[j]==(1u<<j));S[j]=a[j];}
  for(U j=5;j<11;j++){++S[5+a[j]];M[a[j]]=sum(M[a[j]],b[j]);}
  auto &P=plan(S);K key;key.fill(~0u);
  for(const auto&T:P.T){
   K x{};for(U a=1;a<8;a++)if(M[a]!=1){
    U r=0;for(U w=M[a];w;w&=w-1)r|=1u<<T.B[__builtin_ctz(w)];x[T.A[a]-1]=r;
   }
   key=min(key,x);
  }
  if(Seen[P.id].insert(key).second){++unique;cout<<l<<'\n';}
  if(raw%262144==0)cerr<<"progress "<<raw<<" unique "<<unique<<" marker-types "<<IDs.size()<<endl;
 }
 cout<<"SUMMARY raw "<<raw<<" unique "<<unique<<" marker-types "<<IDs.size()<<" source-types "<<Plans.size()<<endl;
}
