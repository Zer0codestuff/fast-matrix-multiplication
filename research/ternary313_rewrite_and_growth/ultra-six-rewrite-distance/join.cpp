#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
struct T{uint64_t w; uint32_t ids;};
int main(){
 vector<uint64_t> u; uint64_t x;while(cin>>x)u.push_back(x);
 if(u.size()>=512) return 1;
 vector<T> t;t.reserve(u.size()*(u.size()-1)*(u.size()-2)/6);
 for(unsigned i=0;i<u.size();i++)for(unsigned j=i+1;j<u.size();j++)for(unsigned k=j+1;k<u.size();k++)
  t.push_back({u[i]^u[j]^u[k],(i<<18)|(j<<9)|k});
 sort(t.begin(),t.end(),[](auto a,auto b){return a.w<b.w;});
 // For six distinct nonzero projective binary words summing to zero,
 // a proper dependence must be a triple and its complement a triple.
 // Checking the 20 triples is sufficient.
 for(size_t p=0,q;p<t.size();p=q){
  for(q=p+1;q<t.size()&&t[q].w==t[p].w;q++){}
  if(t[p].w==0)continue;
  for(size_t a=p;a<q;a++)for(size_t b=p;b<q;b++){
   auto i=t[a].ids;auto j=t[b].ids;if((i&511)>=(j>>18))continue;
   array<unsigned,6> v={i>>18,(i>>9)&511,i&511,j>>18,(j>>9)&511,j&511};
   bool ok=true;for(int e=0;e<4&&ok;e++)for(int f=e+1;f<5&&ok;f++)
    for(int g=f+1;g<6;g++)if((u[v[e]]^u[v[f]]^u[v[g]])==0){ok=false;break;}
   if(ok){for(auto a:v)cout<<a<<" ";cout<<"\n";}
  }
 }
}
