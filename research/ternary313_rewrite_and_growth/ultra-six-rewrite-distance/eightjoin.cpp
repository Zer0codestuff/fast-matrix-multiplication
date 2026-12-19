#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using u64=uint64_t;
struct Q{u64 w,ids;};
struct Pair{int i,j;u64 w;};
using M=vector<vector<u64>>;
unsigned h(u64 x){unsigned t=0;u64 s=0x63d547ba238134d1ull;while(x){if(x&1)t^=s&127;x>>=1;s^=s<<13;s^=s>>7;s^=s<<17;}return t;}
unsigned dep(const vector<u64>&m,const array<int,8>&ids){
 array<u64,8> v{};array<unsigned,8>w{};unsigned sz=0,d=0;
 for(unsigned i=0;i<8;i++){u64 x=m[ids[i]];unsigned y=1<<i;
 for(unsigned j=0;j<sz;j++){auto z=x^v[j];if(z<x){x=z;y^=w[j];}}
 if(x){v[sz]=x;w[sz++]=y;}else d|=y;}
 return d;
}
int main(int argc,char** argv){
 bool return_all=(argc==2 && string(argv[1])=="--all");
 int n,a;if(!(cin>>n>>a)||n>511||a<0||a>2)return 1;M m(3,vector<u64>(n));for(auto&f:m)for(auto&x:f)cin>>x;
 vector<u64> u;map<u64,int> ix;vector<vector<int>> orbit;
 for(int i=0;i<n;i++){auto w=m[a][i];if(!ix.count(w)){ix[w]=u.size();u.push_back(w);orbit.emplace_back();}orbit[ix[w]].push_back(i);}
 int N=u.size();vector<vector<Pair>> grp(128);for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){auto w=u[i]^u[j];grp[h(w)].push_back({i,j,w});}
 uint64_t count=0,simple=0,numq=0;
 // An elementary abelian group partition keeps each quartic join in memory.
 // There is no random rejection: every exact 4+4 collision occurs in one bucket.
 for(int bin=0;bin<128;bin++){
  vector<Q> qs;qs.reserve(3000000);
  for(int g=0;g<128;g++)for(auto p:grp[g])for(auto q:grp[bin^g])if(p.j<q.i){
   auto w=p.w^q.w;if(w)qs.push_back({w,(u64(p.i)<<27)|(u64(p.j)<<18)|(u64(q.i)<<9)|u64(q.j)});
  }
  numq+=qs.size();sort(qs.begin(),qs.end(),[](auto p,auto q){return p.w<q.w;});
  for(size_t i=0,j;i<qs.size();i=j){
   for(j=i+1;j<qs.size()&&qs[j].w==qs[i].w;j++){}
   for(size_t k=i;k<j;k++)for(size_t l=i;l<j;l++){
    auto p=qs[k].ids,q=qs[l].ids;if((p&511)>=(q>>27))continue;
    array<int,8> v{};for(int e=3;e>=0;e--){v[e]=p&511;v[e+4]=q&511;p>>=9;q>>=9;}
    // Minimality: on a zero sum of eight distinct nonzero words the only
    // possible smaller circuits have size three or four, up to complement.
    bool ok=true;array<u64,28> pairs{};int np=0;
    for(int e=0;e<7&&ok;e++)for(int f=e+1;f<8&&ok;f++){
     auto w=u[v[e]]^u[v[f]];for(auto id:v)if(u[id]==w){ok=false;break;}
     for(int g=0;g<np;g++)if(pairs[g]==w){ok=false;break;}
     pairs[np++]=w;
    }
    if(!ok)continue;simple++;
    array<int,8> ids{};
    auto emit=[&](auto &self,int j)->void{
     if(j<8){for(int t:orbit[v[j]]){ids[j]=t;self(self,j+1);}return;}
     count++;auto f=dep(m[(a+1)%3],ids),g=dep(m[(a+2)%3],ids);
     if(return_all || (f|g)==255){auto t=ids;sort(t.begin(),t.end());for(int id:t)cout<<id<<" ";cout<<"\n";}
    };emit(emit,0);
   }
  }
 }
 cerr<<"axis "<<a<<" nonzero quartets "<<numq<<" projective circuits "<<simple<<" labeled circuits "<<count<<"\n";
}
