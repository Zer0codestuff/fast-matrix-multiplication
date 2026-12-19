#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using U=uint32_t;
struct Term{U a,b;int w;};struct Path{array<U,8> U0;int w;};int n;vector<Term>A;vector<Path>B;map<array<int,3>,pair<int,U>>price;
void check(U H){int m=__builtin_popcount(H),s=0,p=0;assert(m>=1&&m<n);
 for(auto [a,b,w]:A)s+=w*bool((a&H)&&(b&H));
 for(auto &P:B){auto [P0,w]=P;array<bool,4>v{};for(int j=0;j<4;j++)v[j]=bool((P0[2*j]&H)&&(P0[2*j+1]&H));int z=0;for(int j=0;j<4;j++)z+=int(v[j]);int k=int(v[0]&&v[1])+int(v[2]&&v[3]);k=max(k,int(v[1]&&v[2]));s+=w*(z-2*k);p+=w*k;}
 array<int,3>r{m,s,p};++price[r].first;price[r].second=H;
}
U pattern(int t,int i){return (U(t&1)<<i)|(U((t>>1)&1)<<(i+n/2));}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int a,b;cin>>n>>a>>b;A.resize(a);B.resize(b);for(auto &[a,b,w]:A)cin>>a>>b>>w;for(auto &[R,w]:B){for(auto &u:R)cin>>u;cin>>w;}
 int d=n/2,sz=d-2;for(int m0=0;m0<=sz;m0++)for(int m1=0;m1<=sz-m0;m1++)for(int m2=0;m2<=sz-m0-m1;m2++){int c[]={m0,m1,m2,sz-m0-m1-m2};U H=0;int k=2;for(int t=0;t<4;t++)for(int r=0;r<c[t];r++)H|=pattern(t,k++);assert(k==d);
 for(int x=0;x<4;x++)for(int y=0;y<4;y++){U q=H|pattern(x,0)|pattern(y,1);if(q&&__builtin_popcount(q)<n)check(q);}}
 for(auto &[F,K]:price)cout<<F[0]<<" "<<F[1]<<" "<<F[2]<<" "<<K.first<<" "<<K.second<<"\n";
}
