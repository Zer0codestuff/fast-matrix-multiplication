#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <map>
using namespace std;
using U=__uint128_t;
struct Opt {int lo,hi,bits;U S;};
int cnt(U u){return __builtin_popcountll((uint64_t)u)+__builtin_popcountll((uint64_t)(u>>64));}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);int N,L;if(!(cin>>N>>L))return 1;
 int a0=N+1;auto id=[&](int a,int b,int c){return (a*a0+b)*a0+c;};
 vector<long long>A(a0*a0*a0);for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++)cin>>A[id(a,b,c)];
 auto get=[&](array<int,3>q){sort(q.begin(),q.end());return A[id(q[0],q[1],q[2])];};
 vector<int>D={28,29,30,31,32,33,34,35,36,37,38,39,40};map<int,long long>W;for(int n:D)W[n]=get({n,n,n});
 for(int j=0;j<L;j++){
  array<int,3>p;int r,i;cin>>p[0]>>p[1]>>p[2]>>r>>i;assert(r<=128&&r>0);vector<array<array<int,2>,3>>V(r);U full=(r==128)?~U(0):((U(1)<<r)-1);
  for(auto&v:V)for(auto&t:v)cin>>t[0]>>t[1];
  vector<pair<U,int>>pat[3][12];
  for(int m=0;m<3;m++)for(int b=0;b<(1<<p[m]);b++){
    int j=__builtin_popcount(b);if(j==p[m])continue;
    U w=0;for(int k=0;k<r;k++)if(!(V[k][m][0]&b)||!(V[k][m][1]&b))w|=U(1)<<k;
    auto&v=pat[m][j];bool keep=true;for(auto[s,x]:v)if((s|w)==s){keep=false;break;}if(!keep)continue;
    v.erase(remove_if(v.begin(),v.end(),[&](auto q){return (q.first|w)==w;}),v.end());v.push_back({w,b});
  }
  for(int n:D){
    vector<Opt> opts[3];
    for(int m=0;m<3;m++){
      if(n%p[m]==0)opts[m].push_back({n/p[m],n/p[m],0,full});
      for(int q=1;q<=7;q++)for(int l=1;l<p[m];l++){
         int v=n-l*q;if(v<p[m]||v%p[m]!=0)continue;int u=v/p[m];for(auto[s0,b0]:pat[m][l])opts[m].push_back({u,u+q,b0,s0});
      }
    }
    for(auto X:opts[0])for(auto Y:opts[1]){
      array<U,4>T={X.S&Y.S,(~X.S)&Y.S,X.S&(~Y.S),(~X.S)&(~Y.S)&full};
      for(auto Z:opts[2]){
       if(r*get({X.lo,Y.lo,Z.lo})>=W[n])continue;
       array<int,8>S;long long t=0;
       for(int h=0;h<4;h++){
          S[h]=cnt(T[h]&Z.S);S[h+4]=cnt(T[h]&~Z.S);
          array<int,3> q={(h&1)?X.hi:X.lo,(h&2)?Y.hi:Y.lo,Z.lo};
          t+=get(q)*S[h];q[2]=Z.hi;t+=get(q)*S[h+4];
       }
       if(t>=W[n])continue;W[n]=t;
       cout<<n<<" "<<i<<" "<<t<<" "<<X.lo<<" "<<X.hi<<" "<<X.bits<<" "<<Y.lo<<" "<<Y.hi<<" "<<Y.bits<<" "<<Z.lo<<" "<<Z.hi<<" "<<Z.bits;
       for(int x:S)cout<<" "<<x;cout<<"\n";
      }
    }
  }
 }
}
