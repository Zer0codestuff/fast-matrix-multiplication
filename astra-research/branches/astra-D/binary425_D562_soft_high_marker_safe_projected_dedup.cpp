#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,15>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=14;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
struct Iso{
 array<U,8>A{};
 array<U,32>B{};
};
vector<Iso>make(int t){
 array<U,5>A=t?array<U,5>{3,3,5,7,7}:array<U,5>{1,2,5,5,6};
 array<U,3>G=t?array<U,3>{2,4,6}:array<U,3>{3,4,7};
 vector<Iso>out;
 for(U a=1;a<8;a++)for(U b=1;b<8;b++)for(U c=1;c<8;c++){E P;P.ins(a);P.ins(b);P.ins(c);if(P.r!=3)continue;
  Iso I;
  for(U x=1;x<8;x++)I.A[x]=(x&1?a:0)^(x&2?b:0)^(x&4?c:0);
  if(I.A[G[1]]!=G[1]||I.A[G[0]]==G[1]||I.A[G[2]]==G[1])continue;
  if((I.A[G[0]]!=G[0]&&I.A[G[0]]!=G[2])||(I.A[G[2]]!=G[0]&&I.A[G[2]]!=G[2]))continue;
  array<U,5>Q{0,1,2,3,4};
  do{
   bool ok=true;for(int j=0;j<5;j++)if(I.A[A[j]]!=A[Q[j]])ok=false;if(!ok)continue;
   for(U x=1;x<32;x++)I.B[x]=I.B[x&(x-1)]^(1u<<Q[__builtin_ctz(x)]);
   out.push_back(I);
  }while(next_permutation(Q.begin(),Q.end()));
 }
 assert(out.size());return out;
}
struct Meta{uint64_t id;U transform;string line;};
U mask(U a,U b){return 1u|(1u<<a)|(1u<<b)|(1u<<(a^b));}
int main(int argc,char**argv){
 int t=stoi(argv[1]);auto Iso=make(t);array<U,3>G=t?array<U,3>{2,4,6}:array<U,3>{3,4,7};
 map<array<U,8>,Meta>Seen;
 string line;uint64_t raw=0;bool certificate=argc>=3;
 while(getline(cin,line))if(line.starts_with("PASS ")){
  U v[5];istringstream I(line.substr(5));for(int j=0;j<5;j++)I>>v[j];assert(I);++raw;
  array<U,8>M{},best{};M[G[0]]=mask(v[0],v[1]);M[G[1]]=1u|(1u<<v[2]);M[G[2]]=mask(v[3],v[4]);best.fill(~0u);
  U g=0;
  for(U i=0;i<Iso.size();i++){
    auto &T=Iso[i];array<U,8>R{};
    for(U a:G)for(U x=M[a];x;x&=x-1)R[T.A[a]]|=1u<<T.B[__builtin_ctz(x)];
    if(R<best)g=i,best=R;
  }
  auto it=Seen.find(best);
  if(it==Seen.end()){
   Seen.emplace(best,Meta{raw,g,line});
   if(certificate)cout<<"REP "<<raw<<'\n';else cout<<line<<'\n';
  } else if(certificate){
   auto &F=Iso[g],&T=Iso[it->second.transform];array<U,8>Ar{};array<U,32>Br{};
   for(U a=0;a<8;a++)Ar[T.A[a]]=a;
   for(U b=0;b<32;b++)Br[T.B[b]]=b;
   cout<<"ISO "<<raw<<' '<<it->second.id<<" A";for(U a:{1u,2u,4u})cout<<' '<<Ar[F.A[a]];cout<<" B";for(U b:{1u,2u,4u,8u,16u})cout<<' '<<Br[F.B[b]];cout<<'\n';
  }
 }
 cout<<"SUMMARY raw "<<raw<<" unique "<<Seen.size()<<" literal-stabilizer "<<Iso.size()<<endl;
}
