#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <map>
using U=uint32_t;using Z=uint64_t;
struct Key{Z u,v,w;bool operator==(const Key&q)const{return u==q.u&&v==q.v&&w==q.w;}};
struct Hash{std::size_t operator()(const Key&k)const{return k.u*0x9e3779b97f4a7c15ull^(k.v*0xbf58476d1ce4e5b9ull)^(k.w*0x94d049bb133111ebull);}};
Z perm(Z x,const std::array<U,64>&P){Z y=0;for(;x;x&=x-1)y|=1ull<<P[__builtin_ctzll(x)];return y;}
struct Record{U seed,subset;Key k;Z count;};
int main(){
 std::vector<std::array<U,64>>G;
 std::array<U,6>I={0,1,2,3,4,5};
 do{std::array<U,64>A{};for(U x=1;x<64;x++)A[x]=A[x&(x-1)]|(1u<<I[__builtin_ctz(x)]);G.push_back(A);}while(std::next_permutation(I.begin(),I.end()));assert(G.size()==720);
 U n;std::cin>>n;std::unordered_map<Key,U,Hash>M;std::vector<Record>R;Z tests=0,eligible=0;
 for(U i=0;i<n;i++){
  std::array<U,15>A{},B{},C{};for(U q=0;q<15;q++)std::cin>>A[q]>>B[q]>>C[q];
  std::array<U,1<<15>u{},v{},w{};
  for(U x=1;x<(1u<<15);x++){U b=__builtin_ctz(x),y=x&(x-1);u[x]=u[y]^A[b];v[x]=v[y]^B[b];w[x]=w[y]^C[b];}
  for(U m=63;m<(1u<<15);){
   ++tests;
   std::array<U,6>P{};U ni=0;for(U t=m;t;t&=t-1)P[ni++]=__builtin_ctz(t);
   Key k={1,1,1};
   for(U q=1;q<64;q++){
    U f=0;for(U t=q;t;t&=t-1)f|=1u<<P[__builtin_ctz(t)];
    if(!u[f])k.u|=1ull<<q;
    if(!v[f])k.v|=1ull<<q;
    if(!w[f])k.w|=1ull<<q;
   }
   if(k.u!=1&&k.w!=1&&(__builtin_popcountll(k.u)>2||__builtin_popcountll(k.w)>2)){
    ++eligible;
    auto q=M.find(k);if(q==M.end()){
     U t=R.size();R.push_back({i,m,k,0});
     for(const auto&A:G){
      Z a=perm(k.u,A),b=perm(k.v,A),c=perm(k.w,A);
      auto x=M.emplace(Key{a,b,c},t);assert(x.second||x.first->second==t);
      auto y=M.emplace(Key{c,b,a},t);assert(y.second||y.first->second==t);
     }
     q=M.find(k);assert(q!=M.end());
    }
    R[q->second].count++;
   }
   U low=m&-m,r=m+low;m=(((r^m)>>2)/low)|r;
  }
 }
 for(U i=0;i<R.size();i++){auto r=R[i];std::cout<<"ORBIT "<<i<<" "<<r.seed<<" "<<r.subset<<" "<<r.k.u<<" "<<r.k.v<<" "<<r.k.w<<" "<<r.count<<"\n";}
 std::cout<<"DONE "<<n<<" "<<tests<<" "<<eligible<<" "<<R.size()<<" "<<M.size()<<"\n";
}
