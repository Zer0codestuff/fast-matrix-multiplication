#include <algorithm>
#include <array>
#include <climits>
#include <iostream>
#include <vector>
using namespace std;
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int n,p,R,F;
 while(cin>>n>>p>>R>>F){
  const int w=n+1,INF=INT_MAX/4;
  vector<vector<int>> c(R,vector<int>(w));
  for(auto&t:c)for(int j=1;j<=n;j++)cin>>t[j];
  vector<int> G(R),bestw(p);int best=INF,ibest=-1;
  vector<int> S(w*w),T(w*w),B(p*w*w),pfx(w),arg(w);
  vector<int> L(p*w);
  for(int j=0;j<F;j++){
   for(int &q:G)cin>>q;
   fill(L.begin(),L.end(),0);
   for(int t=0;t<R;t++)for(int x=1;x<=n;x++)L[G[t]*w+x]+=c[t][x];
   fill(S.begin(),S.end(),INF);S[n]=0;
   for(int d=0;d<p;d++){
    fill(T.begin(),T.end(),INF);
    for(int s=d;s<=n-(p-d);s++){
     int best_value=INF,pos=-1;
     for(int q=n;q>=1;q--){
       if(S[s*w+q]<best_value){best_value=S[s*w+q];pos=q;}
       if(best_value==INF||s+q>n-(p-d-1))continue;
       if(d+1==p&&s+q!=n)continue;
       if(best_value+L[d*w+q]>=best)continue;
       T[(s+q)*w+q]=best_value+L[d*w+q];
       B[(d*w+s+q)*w+q]=pos;
     }
    }
    S.swap(T);
   }
   for(int q=1;q<=n;q++)if(S[n*w+q]<best){
     best=S[n*w+q];ibest=j;int h=q,s=n;
     for(int d=p-1;d>=0;d--){
        bestw[d]=h;int u=B[(d*w+s)*w+h];s-=h;h=u;
     }
   }
  }
  cout<<best<<" "<<ibest;for(auto q:bestw)cout<<" "<<q;cout<<"\n";
 }
}
