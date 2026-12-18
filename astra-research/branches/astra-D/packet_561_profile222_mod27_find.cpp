#include <cstdio>
#include <vector>
#include <unordered_set>
#include <cstdint>
#include <fstream>
#include <iostream>
using U=uint64_t;
struct T{U p,m;bool operator==(T b)const{return p==b.p&&m==b.m;}};
struct Hash{size_t operator()(T t)const{auto x=t.p^((t.m<<29)|(t.m>>35));x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}};
T minus(T a,T b,U M){
 U x=a.p,y=a.m,f=b.m,g=b.p,X=M^(x|y),F=M^(f|g);
 return {(x&F)|(X&f)|(y&g),(y&F)|(X&g)|(x&f)};
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 std::ifstream in(argv[1]);int i,d,n,q;
 while(in>>i>>d>>n>>q){
  std::vector<T>D(n);std::unordered_set<T,Hash>H;H.reserve(2*n);
  for(auto& u:D){in>>u.p>>u.m;H.insert(u);}
  U mask=(1ull<<d)-1;int passed=0;
  for(int j=0;j<q;j++){
   T v;int z;in>>v.p>>v.m>>z;bool ok=false;
   for(auto u:D)if(H.count(minus(v,u,mask))){ok=true;break;}
   if(ok){if(passed<10)std::cout<<"hit case "<<i<<" affine_index "<<z<<" carries "<<v.p<<" "<<v.m<<std::endl;++passed;}
  }
  std::cout<<"case "<<i<<" projected carry targets "<<q<<" passed "<<passed<<std::endl;
 }
}
