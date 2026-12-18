// Complete meet-in-the-middle search for two free eight-element orbits of simple tensors.
#include <cstdint>
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cassert>
using namespace std;
using u64=uint64_t;
struct Rec{u64 key;uint32_t val;};
void out(uint32_t v){cout<<int(v>>16&255)<<' '<<int(v>>8&255)<<' '<<int(v&255)<<'\n';}
int main(){
 int h;u64 target;cin>>h>>target;assert(h==8&&target);
 array<u64,512> Q;for(auto &u:Q)cin>>u;
 array<array<array<uint8_t,256>,3>,8>M;
 for(auto &g:M)for(auto &H:g)for(auto &v:H){int z;cin>>z;assert(0<=z&&z<=255);v=z;}
 array<array<u64,64>,256> AP{};vector<Rec> R;R.reserve(2100000);
 for(int a=1;a<256;a++){
   int l=a&-a,j=__builtin_ctz(l);
   for(int k=0;k<64;k++)AP[a][k]=AP[a^l][k]^Q[64*j+k];
   bool min_a=true;vector<int> As;
   for(int g=0;g<h;g++){
      if(M[g][0][a]<a){min_a=false;break;}
      if(M[g][0][a]==a)As.push_back(g);
   }
   if(!min_a)continue;
   array<array<u64,8>,256> BP{};
   for(int b=1;b<256;b++){
      int l=b&-b,j=__builtin_ctz(l);
      for(int k=0;k<8;k++)BP[b][k]=BP[b^l][k]^AP[a][8*j+k];
      bool min_b=true;vector<int> Bs;
      for(int g:As){
          if(M[g][1][b]<b){min_b=false;break;}
          if(M[g][1][b]==b)Bs.push_back(g);
      }
      if(!min_b)continue;
      array<u64,256> CP{};
      for(int c=1;c<256;c++){
          int l=c&-c,j=__builtin_ctz(l);
          CP[c]=CP[c^l]^BP[b][j];
          bool min_c=true;int stabilizers=0;
          for(int g:Bs){
              if(M[g][2][c]<c){min_c=false;break;}
              if(M[g][2][c]==c)stabilizers++;
          }
          if(min_c&&stabilizers==1)R.push_back({CP[c],uint32_t(a<<16|b<<8|c)});
      }
   }
 }
 sort(R.begin(),R.end(),[](auto const&a,auto const&b){return a.key<b.key;});
 auto n=R.size();
 R.erase(unique(R.begin(),R.end(),[](auto const&a,auto const&b){return a.key==b.key;}),R.end());
 cout<<"free orbit seeds "<<n<<" distinct syndromes "<<R.size()<<"\n";
 for(auto const&r:R){
    const u64 q=r.key^target;
    if(q<r.key)continue;
    auto it=lower_bound(R.begin(),R.end(),q,[](auto const&a,u64 v){return a.key<v;});
    if(it!=R.end()&&it->key==q){
      cout<<"success\n";out(r.val);out(it->val);return 0;
    }
 }
 cout<<"no compatible pair exhaustive\n";
}
