#include <cassert>
#include <cstdint>
#include <vector>
#include <iostream>
#include <algorithm>
struct P{int r,x,y;};
int main(){using namespace std;ios::sync_with_stdio(false);cin.tie(nullptr);int G,L,M,r0,r1,r2,inc;
 if(!(cin>>G>>L>>M>>r0>>r1>>r2>>inc)||2*G>64)return 2;
 uint64_t full=(1ULL<<G)-1;vector<uint64_t>A(L),B(M);for(auto& x:A)cin>>x;for(auto& x:B)cin>>x;vector<P>out;
 for(int l=0;l<L;l++)for(int m=0;m<M;m++){
   auto w=A[l]|B[m];auto x=w&full,y=w>>G;int a=G-__builtin_popcountll(x|y),c=__builtin_popcountll(x&y),b=G-a-c;
   int r=a*r2+b*r1+c*r0;if(r<inc)out.push_back({r,l,m});
 }
 std::sort(out.begin(),out.end(),[](auto a,auto b){return a.r<b.r;});for(auto v:out)cout<<v.r<<' '<<v.x<<' '<<v.y<<'\n';
}
