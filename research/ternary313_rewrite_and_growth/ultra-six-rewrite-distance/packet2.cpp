#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;using W=uint64_t;
struct Lin{array<W,64>q{};int n=0;W rem(W w)const{for(int j=63;j>=0&&w;j--)if((w>>j&1)&&q[j])w^=q[j];return w;}void push(W w){w=rem(w);if(w){q[63-__builtin_clzll(w)]=w;n++;}}};
int main(){
 int d,b,c,r;cin>>d>>b>>c>>r;if(d>r||b*c>64||r-d>4)return 1;
 Lin U;for(int i=0;i<d;i++){W z;cin>>z;U.push(z);}if(U.n!=d)return 1;
 unordered_map<W,int>ix{{0,0}};vector<W>Z{0};vector<vector<W>> G(1);
 for(int y=1;y<1<<b;y++)for(int x=1;x<1<<c;x++){W w=0;for(int j=0;j<b;j++)if(y>>j&1)w|=W(x)<<(c*j);auto t=U.rem(w);auto[it,f]=ix.emplace(t,G.size());if(f){Z.push_back(t);G.emplace_back();}G[it->second].push_back(w);}
 array<W,16>L{};array<int,16>ids{};unsigned long long tries=0,eligible=0;int maxatoms=0,maxrank=0;
 auto dfs=[&](auto &self,int depth,int start,int sz)->bool{
  tries++;maxatoms=max(sz,maxatoms);
  int span=1<<depth;
  if(sz>=d+depth){
   eligible++;Lin V;vector<W>basis;for(int j=0;j<span;j++)if(ids[j]>=0)for(auto w:G[ids[j]]){int n=V.n;V.push(w);if(V.n>n)basis.push_back(w);}
   maxrank=max(maxrank,V.n);
   if(V.n==d+depth){cout<<"WIN";for(W w:basis)cout<<" "<<w;cout<<"\n";return true;}
  }
  if(depth==r-d)return false;
  for(int z=start;z<int(Z.size());z++){
   bool independent=true;for(int j=0;j<span;j++)if(L[j]==Z[z]){independent=false;break;}if(!independent)continue;
   int size=sz;for(int j=0;j<span;j++){
    L[span+j]=L[j]^Z[z];auto it=ix.find(L[span+j]);ids[span+j]=it==ix.end()?-1:it->second;
    if(ids[span+j]>=0)size+=G[ids[span+j]].size();
   }
   if(self(self,depth+1,z+1,size))return true;
  }
  return false;
 };
 if(dfs(dfs,0,1,int(G[0].size())))return 0;
 cout<<"NO "<<tries<<" "<<eligible<<" "<<maxatoms<<" "<<maxrank<<"\n";
}
