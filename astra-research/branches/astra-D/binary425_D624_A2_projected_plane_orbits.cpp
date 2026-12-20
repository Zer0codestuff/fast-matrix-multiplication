#define main d614_main
#include "binary425_D614_clean13_unmarked_projected_isotopy.cpp"
#undef main
#include <fstream>
#include <unordered_set>
vector<array<U,2>>B;
array<U,155>D{};
U root(U i){return D[i]==i?i:D[i]=root(D[i]);}
unordered_map<U,U>J;
U mask(U u,U v){return (1u<<u)|(1u<<v)|(1u<<(u^v));}
using BB=array<U,32>;
uint64_t nodes=0,autos=0;
void finish(const Chart&C,const Perm&A,const array<U,32>&P,const E&Q,const E&T,bool&change,U&count){
 ++nodes;U v=0,choices=0;array<U,256>M{};
 for(U b=1;b<32;b++)if(T.rem(b))M[C.sigB[b]]|=1u<<b;
 for(U x=1;x<32;x++){
   const auto [z,b]=Q.solve(x);
   if(!z){if(P[x]!=C.sigB[b])return;}
   else{
     U O=M[P[x]];if(!O)return;
     const auto n=__builtin_popcount(O);
     if(!v||n<__builtin_popcount(choices))v=x,choices=O;
   }
 }
 if(!v){
  assert(Q.r==5);++count;++autos;bool did=false;
  BB F{};for(U i=1;i<32;i++)F[i]=Q.solve(i).second;
  for(U i=0;i<155;i++){
   auto[a,b]=B[i];U x=root(i),y=root(J.at(mask(F[a],F[b])));
   if(x!=y){D[max(x,y)]=min(x,y);did=true;}
  }
  if(did){
   change=true;cout<<"AUTO "<<C.id<<" A";for(U i:{1u,2u,4u})cout<<' '<<A[i];
   cout<<" B";for(U i:{1u,2u,4u,8u,16u})cout<<' '<<F[i];cout<<'\n';
  }
  return;
 }
 for(U w=choices;w;w&=w-1){
  const U b=__builtin_ctz(w);
  E R=Q,U0=T;R.ins(v,b);U0.ins(b);finish(C,A,P,R,U0,change,count);
 }
}
int main(int argc,char**argv){
 init();for(U a=1;a<32;a++)for(U b=a+1;b<32;b++)if(b<(a^b)){J.emplace(mask(a,b),B.size());B.push_back({a,b});}assert(B.size()==155);
 string l;uint64_t charts=0,ors=0;unsigned lo=1,hi=1000000;if(argc>2)lo=stoi(argv[1]),hi=stoi(argv[2]);
 unsigned input=0;
 while(getline(cin,l))if(l.starts_with("REP ")){
  if(++input<lo||input>hi)continue;
  auto j=l.find(" PASS ");U id=stoul(l.substr(4,j-4));Chart C(l.substr(j+1),id);
  for(U i=0;i<155;i++)D[i]=i;
  bool change=false;U count=0;
  // Canonical-tag coordinates need not be preserved by this automorphism. The
  // whole projected stripe is checked by exact seven-fibre equality.
  for(const auto&A:G){
   bool good=true;for(U a=1;a<8;a++)if(C.N[a]!=C.N[A[a]]){good=false;break;}if(!good)continue;
   array<U,32>P{};for(U b=1;b<32;b++)for(U a=1;a<8;a++)if(C.sigB[b]>>a&1)P[b]|=1u<<A[a];
   finish(C,A,P,E{},E{},change,count);
  }
  assert(count);cout<<"PLAN "<<id;U r=0;
  for(U i=0;i<155;i++)if(root(i)==i)cout<<' '<<i,++r;
  cout<<" ; "<<count<<' '<<r<<'\n';
  ++charts;ors+=r;
  if(charts%16==0)cerr<<"progress "<<charts<<" W_orbits "<<ors<<" nodes "<<nodes<<" autos "<<autos<<endl;
 }
 cout<<"SUMMARY charts "<<charts<<" W_orbits "<<ors<<" nodes "<<nodes<<" autos "<<autos<<endl;
}
