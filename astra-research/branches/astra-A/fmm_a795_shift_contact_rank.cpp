#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <set>
#include <string>
#include <vector>
using U=__uint128_t;
using I=std::uint64_t;
struct Hash{std::size_t operator()(U x)const{
 I a=I(x),b=I(x>>64);
 a^=(b+0x9e3779b97f4a7c15ULL+(a<<6)+(a>>2));
 a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);
}};
struct S{
 std::array<U,128>p{};std::vector<int>idx;int n=0;
 bool push(U x){
  for(int j:idx)if((x>>j)&1)x^=p[j];
  if(!x)return false;
  I hi=I(x>>64);int j=hi?127-__builtin_clzll(hi):63-__builtin_clzll(I(x));
  p[j]=x;idx.insert(std::lower_bound(idx.begin(),idx.end(),j,std::greater<int>()),j);++n;return true;
 }
 U red(U x)const{for(int j:idx)if((x>>j)&1)x^=p[j];return x;}
};
struct El{U grade,mat;};
struct Gr{U first=0;std::vector<U>rest;};
int main(int argc,char**argv){
 int d,e,f,a,b,n;std::cin>>d>>e>>f>>a>>b>>n;
 assert(d>0&&e>0&&f>0&&f<=15&&d*e<128&&n==14);
 std::vector<std::array<unsigned,3>>T(n);for(auto&v:T)std::cin>>v[0]>>v[1]>>v[2];
 int fixed=-1;if(argc>1)fixed=std::stoi(argv[1]);
 int secs=(argc>2?std::stoi(argv[2]):90);
 auto start=std::chrono::steady_clock::now();
 auto timeup=[&]{return std::chrono::steady_clock::now()-start>std::chrono::seconds(secs);};
 auto ab=[&](unsigned x,unsigned y){U z=0;while(x){int i=__builtin_ctz(x);x^=(1u<<i);z|=U(y)<<(i*e);}return z;};
 auto print=[&](U x){std::cout<<I(x>>64)<<':'<<I(x);};
 std::vector<U> rows(f);
 for(int k=0;k<f;++k){U x=0;for(auto u:T)if(u[2]>>k&1)x^=ab(u[0],u[1]);rows[k]=x;}
 int pivot=__builtin_ctz(unsigned(a));
 S Y0;
 for(int k=0;k<f;++k)if(k!=pivot)assert(Y0.push(rows[k]^((a>>k&1)?rows[pivot]:0)));
 assert(Y0.red(rows[pivot]));
 std::vector<El> Atoms;
 for(unsigned x=1;x<(1u<<d);++x)for(unsigned y=1;y<(1u<<e);++y){U z=ab(x,y);Atoms.push_back({Y0.red(z),z});}
 int yes=0,no=0,unk=0;
 for(int p=0;p<(1<<e);++p){
  if(fixed>=0&&p!=fixed)continue;
  if(timeup())break;
  U m0=rows[pivot]^ab(b,p);
  S H;H.push(Y0.red(m0));
  int target=Y0.n+H.n,left=13-target;
  if(left>2){++unk;std::cout<<"p "<<p<<" unknown rankdrop\n";continue;}
  std::unordered_map<U,Gr,Hash>G;G.reserve(Atoms.size());
  for(auto a:Atoms){
   U q=H.red(a.grade);
   auto &v=G[q];
   if(v.first)v.rest.push_back(a.mat);else v.first=a.mat;
  }
  S Z;const Gr &zero=G.at(0);Z.push(zero.first);for(U v:zero.rest)Z.push(v);

  int need=target-Z.n;assert(need>=0);
  std::vector<U> P;std::unordered_map<U,S,Hash> B0;
  for(auto&[q,v]:G)if(q&&!v.rest.empty()){
   S W;for(U x:v.rest)W.push(Z.red(x^v.first));
   if(W.n){P.push_back(q);B0.emplace(q,std::move(W));}
  }
  std::sort(P.begin(),P.end());
  std::array<U,3>witness{};
  bool found=(need==0),complete=true;
  int flags=0,maxg=0;
  std::set<std::array<U,3>>done;
  auto test=[&](U q,U r){
   if(found)return;
   std::array<U,3>F{q,r,q^r};std::sort(F.begin(),F.end());
   if(!done.insert(F).second)return;
   ++flags;S W;
   for(int i=0;i<3;++i)if(F[i]&&(i==0||F[i]!=F[i-1])){
    auto t=B0.find(F[i]);if(t!=B0.end())for(int k:t->second.idx)W.push(t->second.p[k]);
   }
   if(F[0]&&G.contains(F[0])&&G.contains(F[1])&&G.contains(F[2]))
    W.push(Z.red(G.at(F[0]).first^G.at(F[1]).first^G.at(F[2]).first));
   maxg=std::max(maxg,W.n);
   if(W.n>=need){found=true;witness=F;}
  };
  if(left>=1&&!found)for(U q:P)test(q,0);
  if(left>=2&&!found){
   for(size_t i=0;i<P.size()&&!found;++i)for(size_t j=i+1;j<P.size()&&!found;++j)test(P[i],P[j]);
   for(U q:P){
    if(found)break;
    if(B0.at(q).n<need-1)continue;
    for(auto&[r,v]:G)if(r&&r!=q){test(q,r);if(found)break;}
   }
   if(!found&&need<=1){complete=false;} // 0-productive triangle not inferred.
  }
  if(found)++yes;else if(complete)++no;else ++unk;
  std::cout<<"p "<<p<<" "<<(found?"yes":complete?"no":"unknown")<<" H "<<H.n<<" left "<<left<<" need "<<need
    <<" productive "<<P.size()<<" flags "<<flags<<" max "<<maxg<<"\n";
  if(found){
   // Emit physical paired basis of entire flag for independent lift reconstruction.
   S W;std::vector<U>Bs;
   for(auto el:Atoms){
    U q=H.red(el.grade);
    if(q&&std::find(witness.begin(),witness.end(),q)==witness.end())continue;
    if(W.push(el.mat))Bs.push_back(el.mat);
   }
   assert(W.n<=13&&!W.red(m0));for(int k:Y0.idx)assert(!W.red(Y0.p[k]));
   std::cout<<"basis "<<p;
   for(U x:Bs){std::cout<<' ';print(x);}std::cout<<"\n";
  }
  std::cout.flush();
 }
 std::cout<<"FINAL counts "<<yes<<' '<<no<<' '<<unk<<"\n";
}
