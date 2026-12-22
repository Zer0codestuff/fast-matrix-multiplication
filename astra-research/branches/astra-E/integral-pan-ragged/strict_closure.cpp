#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Q=array<int,3>;
struct R {int cost;array<Q,2> req{};int how=-1;};
int H,N;
vector<R> M;
int at(Q a){sort(a.begin(),a.end());return (a[0]*N+a[1])*N+a[2];}
int cost(Q a){return M[at(a)].cost;}
int main(int argc,char**argv){
 H=atoi(argv[1]);N=H+1;M.resize(N*N*N);
 vector<vector<int>> divs(N);
 for(int i=1;i<=H;++i)for(int j=1;j<=i;++j)if(i%j==0)divs[i].push_back(j);
 for(int a=1;a<=H;++a)for(int b=a;b<=H;++b)for(int c=b;c<=H;++c)M[at({a,b,c})].cost=a*b*c;
 int r,a,b,c,id=0;
 while(cin>>a>>b>>c>>r){
  if(max({a,b,c})>H||min({a,b,c})<1)continue;
  auto &z=M[at({a,b,c})];if(r<z.cost){z.cost=r;z.how=id;}
  ++id;
 }
 vector<Q>D;
 for(int a=1;a<=H;++a)for(int b=a;b<=H;++b)for(int c=b;c<=H;++c)D.push_back({a,b,c});
 long long change=0;
 for(int t=0;t<20;++t){
   change=0;
   for(auto x:D){
     R &V=M[at(x)];
     auto witness=[&](int val,int how,Q P,Q L){if(val<V.cost){V={val,{P,L},how};++change;}};
     // Pull back from larger shapes, including trusted matched seeds.
     for(int d=0;d<3;++d)if(x[d]<H){auto Y=x;++Y[d];witness(cost(Y),-2,Y,{});}
     for(int d=0;d<3;++d)for(int u=1;2*u<=x[d];++u){
       auto U=x,W=x;U[d]=u;W[d]-=u;
       witness(cost(U)+cost(W),-3,U,W);
     }
     for(int i:divs[x[0]])for(int j:divs[x[1]])for(int k:divs[x[2]]){
       Q C={i,j,k},D={x[0]/i,x[1]/j,x[2]/k};
       if(i*j*k==1||i*j*k==x[0]*x[1]*x[2])continue;
       witness(cost(C)*cost(D),-4,C,D);
     }
   }
   cerr<<t<<":"<<change<<"\n";
   if(!change)break;
 }
 assert(change==0);
 for(auto x:D){auto V=M[at(x)];
   cout<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<V.cost<<" "<<V.how;
   for(Q q:V.req)for(int z:q)cout<<" "<<z;
   cout<<"\n";
 }
}
