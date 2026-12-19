#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using u64=uint64_t;
struct Set{array<int,8> v{};int n=0;};
u64 pack(const Set&s){u64 z=0;for(int i=0;i<s.n;i++)z=(z<<9)|(s.v[i]+1);return z;}
Set unpack(u64 z){Set s;while(z){s.v[s.n++]=int(z&511)-1;z>>=9;}reverse(s.v.begin(),s.v.begin()+s.n);return s;}
u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
struct Hash{size_t operator()(u64 x)const{return mix(x);}};
using Table=unordered_set<u64,Hash>;
Set join(const Set&a,const Set&b){
 Set s;int i=0,j=0;
 while(i<a.n||j<b.n){
  int x=(i<a.n?a.v[i]:1000),y=(j<b.n?b.v[j]:1000);
  if(s.n==8){s.n=9;return s;}s.v[s.n++]=min(x,y);if(x<=y)i++;if(y<=x)j++;
 }
 return s;
}
int n;vector<u64> m[3];
#ifdef SIGNED_SHORT
#include "signed_narrow.inc"
#else
unsigned dep(int a,const Set&s){
 array<u64,8> v{};array<unsigned,8>w{};unsigned sz=0,d=0;
 for(int i=0;i<s.n;i++){u64 x=m[a][s.v[i]];unsigned y=1<<i;
 for(unsigned j=0;j<sz;j++){auto z=x^v[j];if(z<x){x=z;y^=w[j];}}
 if(x){v[sz]=x;w[sz++]=y;}else d|=y;}
 return d;
}
#endif
int covered(const Set&s){
 int f=(1<<s.n)-1;unsigned a=dep(0,s),b=dep(1,s);if((a|b)!=unsigned(f))return 0;
 unsigned c=dep(2,s);return ((a&b)|(b&c)|(a&c))==unsigned(f);
}
using Bits=array<u64,5>;
unordered_map<u64,Bits,Hash> inv[3];array<u64,1u<<18> cache7{};
unsigned long long nt=0,ct=0;
u64 outchoose[314][9];Table emitted;
void init_output(){for(int i=0;i<314;i++){outchoose[i][0]=1;for(int k=1;k<=8&&k<=i;k++)outchoose[i][k]=outchoose[i-1][k-1]+outchoose[i-1][k];}}
void test(const Set&s){nt++;if(covered(s)){u64 z=0;for(int i=0;i<s.n;i++)z+=outchoose[s.v[i]][i+1];if(!emitted.insert(z).second)return;cout<<s.n;for(int i=0;i<s.n;i++)cout<<" "<<s.v[i];cout<<"\n";}}
void ext(const Set&s){
 u64 z=pack(s);auto &old=cache7[mix(z)&(cache7.size()-1)];if(z==old)return;old=z;ct++;
 Bits b[3]{};
#ifdef SIGNED_SHORT
 extras(s,b);
#else
 for(int a=0;a<3;a++){
  array<u64,128> vals;vals[0]=0;int sz=1;
  for(int j=0;j<7;j++){
   u64 x=m[a][s.v[j]];
   for(int k=0;k<sz;k++){
    u64 y=vals[k]^x;vals[sz+k]=y;
    auto it=inv[a].find(y);if(it!=inv[a].end()){for(int l=0;l<5;l++)b[a][l]|=it->second[l];}
   }sz*=2;
  }
 }
#endif
 for(int l=0;l<5;l++){
  u64 t=(b[0][l]&b[1][l])|(b[1][l]&b[2][l])|(b[0][l]&b[2][l]);
  while(t){int j=l*64+__builtin_ctzll(t);t&=t-1;if(binary_search(s.v.begin(),s.v.begin()+7,j))continue;Set p;p.n=1;p.v[0]=j;test(join(s,p));}
 }
}
int main(){
 if(!(cin>>n)||n>313||n<8)return 1;init_output();
 for(int a=0;a<3;a++)for(int j=0;j<n;j++){u64 z;cin>>z;m[a].push_back(z);inv[a][z][j/64]|=1ull<<(j%64);}
 vector<Set> gs[3][7];vector<Set> sevens;
#ifdef SIGNED_SHORT
 prepare_signed();
#endif
 for(int a=0;a<3;a++){
  int count;cin>>count;for(int j=0;j<count;j++){Set s;cin>>s.n;for(int i=0;i<s.n;i++)cin>>s.v[i];
#ifdef SIGNED_SHORT
  addsigned(s,a);
#endif
  if(s.n==7)sevens.push_back(s);else gs[a][s.n].push_back(s);}
 }
 for(auto &s:sevens)ext(s);
 Table small;
 for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)
  for(int k=2;k<=6;k++)for(int l=2;l<=6;l++){
   int t=max(1,k+l-8);vector<int> idx[7];
   for(int i=1;i<(1<<l);i++)if(__builtin_popcount(unsigned(i))==t)idx[l].push_back(i);
   vector<int> xs;
   for(int i=1;i<(1<<k);i++)if(__builtin_popcount(unsigned(i))==t)xs.push_back(i);
   auto key=[](const Set&s,int h){u64 z=0;while(h){int j=__builtin_ctz(unsigned(h));h&=h-1;z=(z<<9)|(s.v[j]+1);}return z;};
   vector<pair<u64,int>> keys;for(int j=0;j<int(gs[b][l].size());j++)for(auto h:idx[l])keys.emplace_back(key(gs[b][l][j],h),j);
   sort(keys.begin(),keys.end());
   for(auto &x:gs[a][k])for(auto h:xs){
    auto card=key(x,h);auto it=lower_bound(keys.begin(),keys.end(),make_pair(card,-1));
    for(;it!=keys.end()&&it->first==card;it++){
     auto &y=gs[b][l][it->second];u64 lowest=0;int i0=0,j0=0,found=0;
     while(found<t){if(x.v[i0]==y.v[j0]){lowest=(lowest<<9)|(x.v[i0]+1);i0++;j0++;found++;}else if(x.v[i0]<y.v[j0])i0++;else j0++;}
     if(lowest!=card)continue;Set u=join(x,y);if(u.n==8)test(u);else if(u.n==7)ext(u);else small.insert(pack(u));
    }
   }
  }
 cerr<<"short stars "<<small.size()<<" singleton extensions "<<ct<<" checks "<<nt<<"\n";
 // Store the potentially useful labels of every short union, not only
 // the original pair of circuits. Additional labels are certified by dep.
 vector<vector<Set>> stars(n);vector<Set> todo;
 for(auto z:small){Set s=unpack(z);int a=dep(0,s),b=dep(1,s),c=dep(2,s),h=(a&b)|(b&c)|(a&c);for(int i=0;i<s.n;i++)if(h>>i&1)stars[s.v[i]].push_back(s);todo.push_back(s);}
 Table seen=small;vector<Set> done;
 while(!todo.empty()){
  auto s=todo.back();todo.pop_back();unsigned a=dep(0,s),b=dep(1,s),c=dep(2,s),hh=(a&b)|(b&c)|(a&c);
  if(hh==(1u<<s.n)-1){done.push_back(s);continue;}
  int j=__builtin_ctz((~hh)&((1u<<s.n)-1));
  for(auto &x:stars[s.v[j]]){auto u=join(s,x);if(u.n>8)continue;if(u.n==8)test(u);else if(u.n==7)ext(u);else if(seen.insert(pack(u)).second)todo.push_back(u);}
 }
 // A closed support may be the union of completed supports.
 Table seen2;for(auto&s:done)seen2.insert(pack(s));todo=done;
 while(!todo.empty()){auto s=todo.back();todo.pop_back();for(auto&x:done){auto u=join(s,x);if(u.n>8)continue;if(u.n==8)test(u);else if(u.n==7)ext(u);else if(seen2.insert(pack(u)).second)todo.push_back(u);}}
 cerr<<"short reached "<<seen.size()<<" finished "<<done.size()<<" singleton extensions "<<ct<<" checks "<<nt<<"\n";
}
