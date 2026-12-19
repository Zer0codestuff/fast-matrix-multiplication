#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct T{uint64_t w; uint32_t ids;int next;};
unsigned bin(uint64_t x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return (x^(x>>31))&((1u<<22)-1);}
int main(){
 vector<uint64_t> u; uint64_t x;while(cin>>x)u.push_back(x);unsigned n=u.size();if(n>=512)return 1;
 vector<T> t;t.reserve(n*(n-1ull)*(n-2)/6);vector<int> head(1u<<22,-1);
 // Insert earlier triples as we move the first index of the later quadruple.
 for(unsigned a=3;a+3<n;a++){
  unsigned k=a-1;
  for(unsigned i=0;i<k;i++)for(unsigned j=i+1;j<k;j++){auto w=u[i]^u[j]^u[k];auto h=bin(w);t.push_back({w,(i<<18)|(j<<9)|k,head[h]});head[h]=int(t.size())-1;}
  for(unsigned b=a+1;b+2<n;b++)for(unsigned c=b+1;c+1<n;c++){
   uint64_t s=u[a]^u[b]^u[c]; if(!s)continue;
   for(unsigned d=c+1;d<n;d++){
    auto w=s^u[d];if(!w)continue;
    for(int h=head[bin(w)];h>=0;h=t[h].next)if(t[h].w==w){
     auto z=t[h].ids;array<unsigned,7> v={z>>18,(z>>9)&511,z&511,a,b,c,d};
     bool ok=true;for(int e=0;e<5&&ok;e++)for(int f=e+1;f<6&&ok;f++)
      for(int g=f+1;g<7;g++)if((u[v[e]]^u[v[f]]^u[v[g]])==0){ok=false;break;}
     if(ok){for(auto j:v)cout<<j<<" ";cout<<"\n";}
    }
   }
  }
 }
}
