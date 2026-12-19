#include <cassert>
#include <cstdint>
#include <vector>
#include <iostream>
#include <algorithm>
struct P{int z,y,x,u;};
int main(){using namespace std;ios::sync_with_stdio(false);cin.tie(nullptr);int G,L,M,k;
 if(!(cin>>G>>L>>M>>k)||2*G>64)return 2;
 uint64_t full=(1ULL<<G)-1;vector<uint64_t>A(L),B(M);for(auto& x:A)cin>>x;for(auto& x:B)cin>>x;vector<P>out;vector<int> cap(G+1,-1);
 for(int l=0;l<k;l++){int a,b;cin>>a>>b;for(int z=a;z<=G;z++)cap[z]=max(cap[z],b);}
 for(int l=0;l<L;l++)for(int m=0;m<M;m++){
   auto w=A[l]|B[m];auto x=w&full,y=w>>G;int a=G-__builtin_popcountll(x|y),c=__builtin_popcountll(x&y);
   if(c>cap[a])out.push_back({a,c,l,m});
 }
 std::sort(out.begin(),out.end(),[](auto a,auto b){return a.z!=b.z?a.z<b.z:a.y>b.y;});for(auto v:out)cout<<v.z<<' '<<v.y<<' '<<v.x<<' '<<v.u<<'\n';
}
