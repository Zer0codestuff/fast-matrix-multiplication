#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
using namespace std;
using R=array<int,23>;
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int N,a,c,h,L,M,K,v;if(!(cin>>N>>a>>c>>h>>L>>M>>K>>v))return 2;int S=N+1;vector<int>A(S*S*S);auto idx=[S](int a,int b,int c){array<int,3>t={a,b,c};sort(t.begin(),t.end());return (t[0]*S+t[1])*S+t[2];};
 for(int x=1;x<=N;x++)for(int y=x;y<=N;y++)for(int z=y;z<=N;z++)cin>>A[idx(x,y,z)];vector<R>D(L),C(M),B(K);for(auto p:{&D,&C,&B})for(auto& x:*p)for(int&y:x)cin>>y;
 array<array<int,3>,23> P{};int q=c*2;vector<array<int,5>> W;int best=v;
 for(int i=0;i<K;i++){
  int br=1000000000,bs=0,bi=0,bj=0;bool got=false;
  for(int s=1;s<=a/2;s++)for(int j=0;j<L;j++){
   int lb=0;for(int u=0;u<23;u++){int a0=D[j][u]?a-s:s;for(int z=0;z<3;z++)P[u][z]=A[idx(a0,B[i][u],q+h*z)];lb+=P[u][0];}if(lb>=br)continue;
   for(int k=0;k<M;k++){
    int n=0;for(int z=0;z<23;z++){n+=P[z][C[k][z]];if(n>=br)break;}
    if(n<br){br=n;bs=s;bi=j;bj=k;got=true;}
   }
  }
  if(got){W.push_back({br,i,bs,bi,bj});best=min(best,br);}
 }
 std::sort(W.begin(),W.end());for(auto z:W)cout<<z[0]<<' '<<z[1]<<' '<<z[2]<<' '<<z[3]<<' '<<z[4]<<'\n';
}
