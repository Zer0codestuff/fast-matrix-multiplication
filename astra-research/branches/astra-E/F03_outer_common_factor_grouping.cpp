#include <cassert>
#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <iostream>
using namespace std;
using U=__uint128_t;
struct Group{int j;vector<int> v;U b;};struct Pick{long long s;int g;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int N,S,mode;cin>>N>>S>>mode;int a0=N+1;auto id=[&](int a,int b,int c){return (a*a0+b)*a0+c;};
 vector<long long>A(a0*a0*a0),best;
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++)cin>>A[id(a,b,c)];
 best=A;auto get=[&](array<int,3>q){sort(q.begin(),q.end());if(q[0]<=0||q[2]>N)return 1LL<<40;return A[id(q[0],q[1],q[2])];};
 for(int h=0;h<S;h++){
   array<int,3> p;int R,L,g;cin>>p[0]>>p[1]>>p[2]>>R>>L>>g;
   vector<array<array<int,2>,3>>V(R);
   for(auto& T:V)for(auto& u:T)cin>>u[0]>>u[1];
   vector<Group>C(L);for(auto& z:C){int k;cin>>z.j>>k;z.v.resize(k);z.b=0;for(auto& v:z.v){cin>>v;z.b|=U(1)<<v;}}
   if(C.empty())continue;
   using W=vector<array<int,3>>;vector<W> shape;vector<array<int,13>> X[3];
   for(int a=0;a<3;a++)for(int n=p[a];n<=N;n++){
      if(!mode&&n%p[a])continue;
      int q=n/p[a],m=n%p[a],w=(1<<m)-1;
      array<int,13> G;G.fill(0);G[0]=n;
      X[a].push_back(G);
   }
   for(auto x:X[0])for(auto y:X[1])for(auto z:X[2]){
       array<int,3> dims={x[0],y[0],z[0]},q={x[0]/p[0],y[0]/p[1],z[0]/p[2]},m={x[0]%p[0],y[0]%p[1],z[0]%p[2]};
       auto sc=dims;sort(sc.begin(),sc.end());int ix=id(sc[0],sc[1],sc[2]);
       auto lo=get(q);if(!mode&&lo*R<=best[ix]){} // grouping may improve even equal if prior is smaller
       vector<array<int,3>> e(R,q);vector<long long> w(R);long long sum=0;
       array<int,3> high={(1<<m[0])-1,(1<<m[1])-1,(1<<m[2])-1};
       for(int i=0;i<R;i++){
           for(int j=0;j<3;j++)if((V[i][j][0]&high[j])&&(V[i][j][1]&high[j]))e[i][j]++;
           sum+=(w[i]=get(e[i]));
       }
       vector<Pick> save;save.reserve(C.size());
       long long mx=0;
       for(int i=0;i<L;i++){
          auto& D=C[i];int j=(D.j+2)%3; // shared trace leg j0 spans axes j0,j0+1; concatenate along j0+2
          array<int,3> u={0,0,0};long long W0=0;
          for(int k:D.v){
              for(int a=0;a<3;a++){
                 if(a==j)u[a]+=e[k][a];
                 else u[a]=max(u[a],e[k][a]);
              }
              W0+=w[k];
          }
          long long s=W0-get(u);if(s>0){mx+=s;save.push_back({s,i});}
       }
       if(save.empty()||sum-mx>=best[ix])continue;
       sort(save.begin(),save.end(),[](auto x,auto y){ if(x.s!=y.s)return x.s>y.s;return x.g<y.g;});
       U used=0;vector<int> keep;for(auto g:save){auto& D=C[g.g];if(used&D.b)continue;used|=D.b;sum-=g.s;keep.push_back(g.g);}
       if(sum>=best[ix])continue;
       best[ix]=sum;
       cout<<x[0]<<" "<<y[0]<<" "<<z[0]<<" "<<g<<" "<<sum<<" "<<keep.size();for(int k:keep)cout<<" "<<k;cout<<"\n";
   }
 }
}
