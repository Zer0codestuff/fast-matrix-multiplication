#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;using I=long long;using T=array<int,3>;struct Q{I r=1LL<<50;int chart=-1,a,b,c,h;};
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int N,k;cin>>N>>k;int d=N+1;auto id=[d](T s){return (s[0]*d+s[1])*d+s[2];};vector<I>P(d*d*d);vector<Q>L(P.size()),R(P.size());
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){I x;cin>>x;T v={a,b,c};do P[id(v)]=x;while(next_permutation(v.begin(),v.end()));}
 uint64_t cases=0;
 for(int j=0;j<k;j++){int kind,g0,p,q,r,h,m;cin>>kind>>g0>>p>>q>>r>>h>>m;vector<array<int,3>>V(m);for(auto &[a,b,c]:V)cin>>a>>b>>c;
  for(int a=1;p*a<=N;a++)for(int b=1;q*b<=N;b++)for(int z=(kind?1:0);r*z<=N;z++)for(int y=(kind||z==0?1:0);r*z+h*y<=N;y++){
    ++cases;I s=0;bool ok=true;int c=r*z+h*y;assert(c>0);int off=(a*d+b)*d;
    for(auto [u,v,w]:V){int C=z*u+y*v;if(C>N){ok=false;break;}if(C)s+=w*P[off+C];}
    if(!ok||!s)continue;T v={p*a,q*b,c};sort(v.begin(),v.end());Q &q0=(kind?R:L)[id(v)];if(s<q0.r)q0={s,g0,a,b,z,y};
  }
 }
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){int h=id({a,b,c});for(int k=0;k<2;k++){auto q0=(k?R:L)[h];if(q0.chart>=0)cout<<k<<" "<<a<<" "<<b<<" "<<c<<" "<<q0.r<<" "<<q0.chart<<" "<<q0.a<<" "<<q0.b<<" "<<q0.c<<" "<<q0.h<<"\n";}}cerr<<cases<<" chart width configurations\n";
}
