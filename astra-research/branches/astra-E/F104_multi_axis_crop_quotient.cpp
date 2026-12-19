#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using U=uint32_t;using Trio=array<U,3>;
struct Foot{array<U,6> P;int w;};struct Path{array<array<U,6>,4> P;int w;};int n;U ALL;vector<Foot>A;vector<Path>B;map<array<int,4>,pair<array<U,3>,uint64_t>>price;uint64_t cases=0;
bool survive(const array<U,6>&U0,const Trio&K){return (U0[0]&K[0])&&(U0[1]&K[0])&&(U0[2]&K[1])&&(U0[3]&K[1])&&(U0[4]&K[2])&&(U0[5]&K[2]);}
void check(Trio D,int dep){Trio K={ALL^D[0],ALL^D[1],ALL^D[2]};if(!K[0]||!K[1]||!K[2])return;int v=1,s=0,p=0;for(U x:K)v*=__builtin_popcount(x);
 for(auto &[M,w]:A)s+=w*survive(M,K);
 for(auto &[H,w]:B){array<bool,4>u{};for(int j=0;j<4;j++)u[j]=survive(H[j],K);int k=max(int(u[0]&&u[1])+int(u[2]&&u[3]),int(u[1]&&u[2]));s+=w*(int(u[0])+int(u[1])+int(u[2])+int(u[3])-2*k);p+=w*k;}
 array<int,4>r{dep,v,s,p};++cases;++price[r].second;price[r].first=D;
}
Trio add(Trio K,int t,int i){for(int j=0;j<3;j++){K[j]|=(U(t>>(2*j)&1)<<i)|(U(t>>(2*j+1)&1)<<(i+n/2));}return K;}
void rec(Trio K,int t,int i,int rest,int total){check(K,total);if(i==n/2)return;for(int k=t;k<64;k++){int c=__builtin_popcount(unsigned(k));if(c<=rest)rec(add(K,k,i),k,i+1,rest-c,total+c);}}
int main(int argc,char **argv){ios::sync_with_stdio(false);cin.tie(nullptr);int a,b;cin>>n>>a>>b;ALL=n==32?~U(0):(U(1)<<n)-1;A.resize(a);B.resize(b);for(auto &[R,w]:A){for(U &u:R)cin>>u;cin>>w;}for(auto &[R,w]:B){for(auto &u:R)for(U &v:u)cin>>v;cin>>w;}
 int k=stoi(argv[1]);for(int x=0;x<64;x++)for(int y=0;y<64;y++){int z=__builtin_popcount(unsigned(x))+__builtin_popcount(unsigned(y));if(z<=k)rec(add(add({},x,0),y,1),1,2,k-z,z);}
 for(auto &[F,K]:price)cout<<F[0]<<" "<<F[1]<<" "<<F[2]<<" "<<F[3]<<" "<<K.second<<" "<<K.first[0]<<" "<<K.first[1]<<" "<<K.first[2]<<"\n";
 cerr<<cases<<" orbits\n";
}
