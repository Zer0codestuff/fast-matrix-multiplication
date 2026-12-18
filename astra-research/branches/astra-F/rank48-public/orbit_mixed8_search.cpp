// Exact 8+4+4 orbit search; rank-one orbit representatives selected by stabilizer chains.
#include <cstdint>
#include <array>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <iostream>
#include <cassert>
using namespace std;
using u64=uint64_t;
using E=array<u64,8>;
struct Hash{
 size_t operator()(const E &a) const {
   u64 x=0x5c126c7207c14791ULL;
   for(u64 w:a){w^=w>>30;w*=0xbf58476d1ce4e5b9ULL;w^=w>>27;w*=0x94d049bb133111ebULL;w^=w>>31;x^=w+0x9e3779b97f4a7c15ULL+(x<<6)+(x>>2);}
   return size_t(x);
 }
};
struct Rec{u64 key;uint32_t val;};
void out(uint32_t v){cout<<int(v>>16&255)<<' '<<int(v>>8&255)<<' '<<int(v&255)<<'\n';}
void accum(E &v,int a,int b,int c){
   u64 m=0;for(;b;b&=b-1)m|=u64(c)<<(8*__builtin_ctz(unsigned(b)));
   for(;a;a&=a-1)v[__builtin_ctz(unsigned(a))]^=m;
}
E add(E a,const E &b){for(int i=0;i<8;i++)a[i]^=b[i];return a;}
int main(){
 int h,n;u64 target;cin>>h>>n>>target;assert(h==8&&n<=64);
 array<u64,512> Q;for(auto &u:Q)cin>>u;
 E target0;for(auto &u:target0)cin>>u;
 vector<int> p(n);vector<E> K(n);
 for(int i=0;i<n;i++){cin>>p[i];for(auto &u:K[i])cin>>u;if(i)assert(p[i]>p[i-1]);}
 array<array<array<uint8_t,256>,3>,8>M;
 for(auto &g:M)for(auto &H:g)for(auto &v:H){int z;cin>>z;assert(0<=z&&z<=255);v=z;}
 auto compress=[&](const E &v){u64 z=0;for(int i=0;i<n;i++)z|=((v[p[i]/64]>>(p[i]%64))&1)<<i;return z;};
 auto reduce=[&](E v){for(int i=n-1;i>=0;i--)if((v[p[i]/64]>>(p[i]%64))&1)v=add(v,K[i]);return v;};
 array<array<u64,64>,256> AP{};vector<Rec> R;R.reserve(2100000);
 unordered_map<E,vector<Rec>,Hash> P;P.reserve(50000);
 long long n4=0;
 for(int a=1;a<256;a++){
   int l=a&-a,j=__builtin_ctz(l);
   for(int k=0;k<64;k++)AP[a][k]=AP[a^l][k]^Q[64*j+k];
   vector<int> As;bool min_a=true;
   for(int g=0;g<h;g++){
      if(M[g][0][a]<a){min_a=false;break;}
      if(M[g][0][a]==a)As.push_back(g);
   }
   if(!min_a)continue;
   array<array<u64,8>,256> BP{};
   for(int b=1;b<256;b++){
      int l=b&-b,j=__builtin_ctz(l);
      for(int k=0;k<8;k++)BP[b][k]=BP[b^l][k]^AP[a][8*j+k];
      vector<int> Bs;bool min_b=true;
      for(int g:As){
          if(M[g][1][b]<b){min_b=false;break;}
          if(M[g][1][b]==b)Bs.push_back(g);
      }
      if(!min_b)continue;
      array<u64,256> CP{};
      for(int c=1;c<256;c++){
          int l=c&-c,j=__builtin_ctz(l);
          CP[c]=CP[c^l]^BP[b][j];
          bool min_c=true;int st=0;
          for(int g:Bs){
              if(M[g][2][c]<c){min_c=false;break;}
              if(M[g][2][c]==c)st++;
          }
          if(!min_c)continue;
          uint32_t v=uint32_t(a<<16|b<<8|c);
          if(st==1)R.push_back({CP[c],v});
          if(st==2){
              E T{};vector<int>X;
              for(int i=0;i<8;i++)X.push_back((int(M[i][0][a])<<16)|(int(M[i][1][b])<<8)|M[i][2][c]);
              sort(X.begin(),X.end());X.erase(unique(X.begin(),X.end()),X.end());assert(X.size()==4);
              for(int u:X)accum(T,u>>16,u>>8&255,u&255);
              P[reduce(T)].push_back({compress(T),v});n4++;
          }
      }
   }
 }
 sort(R.begin(),R.end(),[](auto const&a,auto const&b){return a.key<b.key;});
 auto n8=R.size();
 R.erase(unique(R.begin(),R.end(),[](auto const&a,auto const&b){return a.key==b.key;}),R.end());
 cout<<"free orbit seeds "<<n8<<" distinct syndromes "<<R.size()<<" 4-orbits "<<n4<<" distinct 4-quotient buckets "<<P.size()<<"\n";
 long long qualified=0;
 E k0=reduce(target0); assert(compress(target0)==target);
 for(auto const&[u,list]:P){
    E v=add(u,k0);
    if(v<u)continue;
    auto jt=P.find(v);if(jt==P.end())continue;
    for(const Rec&a:list)for(const Rec&b:jt->second){
       if(v==u && a.val>=b.val)continue;
       u64 z=a.key^b.key^target;qualified++;
       auto it=lower_bound(R.begin(),R.end(),z,[](auto const&r,u64 w){return r.key<w;});
       if(it!=R.end()&&it->key==z){cout<<"success after quotient matches "<<qualified<<"\n";out(it->val);out(a.val);out(b.val);return 0;}
    }
 }
 cout<<"no compatible pair exhaustive; quotient matches "<<qualified<<"\n";
}
