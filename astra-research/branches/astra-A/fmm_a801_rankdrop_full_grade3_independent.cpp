#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <map>
#include <set>
#include <vector>
using U=__uint128_t;using I=uint64_t;
struct Hash{std::size_t operator()(U x)const{
 I a=I(x),b=I(x>>64);a^=(b+0x9e3779b97f4a7c15ULL+(a<<6)+(a>>2));
 a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);
}};
struct S{
 std::array<U,128>p{};std::vector<int>idx;int n=0;
 bool push(U x){
  for(int j:idx)if((x>>j)&1)x^=p[j];if(!x)return false;
  I hi=I(x>>64);int j=hi?127-__builtin_clzll(hi):63-__builtin_clzll(I(x));
  p[j]=x;idx.insert(std::lower_bound(idx.begin(),idx.end(),j,std::greater<int>()),j);++n;return true;
 }
 U red(U x)const{for(int j:idx)if((x>>j)&1)x^=p[j];return x;}
};
struct Gr{U first=0;std::vector<U>rest,ds;};
int main(int argc,char**argv){
 int d,e,f,a,b,n,w0=32;std::cin>>d>>e>>f>>a>>b>>n;
 if(argc>1)w0=std::stoi(argv[1]);
 int secs=(argc>2?std::stoi(argv[2]):90);
 auto start=std::chrono::steady_clock::now();
 auto timeup=[&]{return std::chrono::steady_clock::now()-start>std::chrono::seconds(secs);};
 std::vector<std::array<unsigned,3>>T(n);for(auto&v:T)std::cin>>v[0]>>v[1]>>v[2];
 auto ab=[&](unsigned x,unsigned y){U z=0;while(y){int i=__builtin_ctz(y);y^=(1u<<i);z|=U(x)<<(i*d);}return z;};
 auto print=[&](U x){std::cout<<I(x>>64)<<':'<<I(x);};
 S Y0;
 for(int k=0;k<f;++k){
  U x=0;for(auto u:T)if(u[2]>>k&1)x^=ab(u[0],u[1]);
  if(a>>k&1)x^=ab(b,w0);
  Y0.push(x);
 }
 assert(Y0.n==10&&13-Y0.n==3);
 std::unordered_map<U,Gr,Hash>G;G.reserve(1u<<(d+e));
 for(unsigned x=1;x<(1u<<d);++x)for(unsigned y=1;y<(1u<<e);++y){
  U z=ab(x,y),q=Y0.red(z);auto &v=G[q];
  if(v.first)v.rest.push_back(z);else v.first=z;
 }
 S Z;const Gr &zero=G.at(0);Z.push(zero.first);for(U v:zero.rest)Z.push(v);
 int need=Y0.n-Z.n;assert(need>=5);
 std::vector<U>P;int maxd=0;
 for(auto&[q,v]:G)if(q&&!v.rest.empty()){
  S W;for(U x:v.rest)W.push(Z.red(x^v.first));
  if(W.n){P.push_back(q);maxd=std::max(maxd,W.n);for(int k:W.idx)v.ds.push_back(W.p[k]);}
 }
 std::sort(P.begin(),P.end());
 std::cout<<"grades "<<G.size()-1<<" zero "<<Z.n<<" productive "<<P.size()<<" largest "<<maxd<<" need "<<need<<"\n";
 assert(maxd==1&&need==5);
 bool found=false,complete=true;std::vector<U>witness;
 std::set<std::vector<U>>visited;
 long tested=0,occ_reject=0,phase1=0,phase2=0;int maxg=0;
 auto plane=[&](U p,U q){
  std::vector<U>B{p,q,p^q};std::sort(B.begin(),B.end());return B;
 };
 auto widen=[&](std::vector<U>B,U c){
  if(std::binary_search(B.begin(),B.end(),c))return B;
  int n=B.size();B.push_back(c);for(int i=0;i<n;++i)B.push_back(B[i]^c);
  std::sort(B.begin(),B.end());return B;
 };
 auto test=[&](const std::vector<U>&F){
  if(found||!complete)return;
  if(timeup()){complete=false;return;}
  std::vector<std::pair<U,const Gr*>>J;
  S D1,GH;
  for(U q:F){
   auto t=G.find(q);if(t==G.end())continue;
   J.push_back({q,&t->second});GH.push(q);
   for(U x:t->second.ds)D1.push(x);
  }
  if(D1.n+static_cast<int>(J.size())-GH.n<need){++occ_reject;return;}
  if(!visited.insert(F).second)return;
  ++tested;
  // Direct lift span and grade dimension, not just counting potentially contributing vectors.
  S W=Z;
  for(auto [q,v]:J){W.push(v->first);for(U x:v->rest)W.push(x);}
  int gg=W.n-GH.n-Z.n;
  maxg=std::max(maxg,gg);
  if(gg>=need){found=true;witness=F;}
 };
 for(U q:P)test({q});
 std::set<std::vector<U>>BB;
 for(size_t i=0;i<P.size();++i)for(size_t j=i+1;j<P.size();++j)BB.insert(plane(P[i],P[j]));
 for(auto B:BB)test(B);
 std::cout.flush();
 // Full ambient-label scan for all two-productive planes (no edge pruning).
 for(auto B:BB){
  if(found||!complete)break;
  if(timeup()){complete=false;break;}
  for(auto &[x,v]:G){
   if(!x||std::binary_search(B.begin(),B.end(),x))continue;
   std::array<U,4>C{x,x^B[0],x^B[1],x^B[2]};
   bool min=true;
   for(U q:C)if(q<x&&G.contains(q)){min=false;break;}
   if(!min)continue;
   int inside=0,nprod=0;
   for(U q:B)if(G.contains(q)){++inside;nprod+=!G.at(q).ds.empty();}
   for(U q:C)if(G.contains(q)){++inside;nprod+=!G.at(q).ds.empty();}
   if(inside+nprod<8)continue;
   auto F=widen(B,x);
   std::vector<U>V;
   for(U q:F)if(G.contains(q)&&!G.at(q).ds.empty())V.push_back(q);
   assert(V.size()>=2);
   if(plane(V[0],V[1])!=B)continue; // count each admissible 3-space once
   ++phase1;
   test(F);
   if(found||!complete)break;
  }
 }
 if(!found&&complete)for(U q:P){
  std::vector<U>E;
  for(auto &[x,v]:G)if(x&&x<(x^q)&&G.contains(x^q))E.push_back(x);
  for(size_t i=0;i<E.size()&&!found&&complete;++i)
   for(size_t j=i+1;j<E.size()&&!found&&complete;++j){
    U u=E[i]^E[j];
    if(!G.contains(u)||!G.contains(u^q))continue;
    std::vector<U>F=widen(plane(q,E[i]),E[j]);
    int c=0;for(U r:F)c+=!G.at(r).ds.empty();
    if(c!=1)continue;
    ++phase2;test(F);
   }
  if(found||!complete)break;
 }
 // Zero productive grades cannot repair five internal dimensions with at most seven grades.
 std::cout<<"FINAL "<<(found?"found":complete?"no":"unknown")<<" shift "<<w0<<" planes "<<BB.size()<<" occupancy_test "<<tested
  <<" occupancy_reject "<<occ_reject<<" phase_general "<<phase1<<" phase_single "<<phase2<<" max "<<maxg<<"\n";
 if(found){
  S W;std::vector<U>C;
  auto add=[&](U x){if(W.push(x))C.push_back(x);};
  add(zero.first);for(auto x:zero.rest)add(x);
  for(U q:witness)if(G.contains(q)){auto&v=G.at(q);add(v.first);for(U x:v.rest)add(x);}
  assert(W.n<=13);for(int j:Y0.idx)assert(!W.red(Y0.p[j]));
  std::cout<<"basis";
  for(U x:C){std::cout<<' ';print(x);}std::cout<<"\n";
 }
}
