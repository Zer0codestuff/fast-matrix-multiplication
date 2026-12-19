#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <set>
#include <numeric>
using namespace std;
struct W{vector<int> cap;array<int,4> wid{};int gauge=-1;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int N,A,B,L;cin>>N>>A>>B>>L;
 int q=N+1;auto id=[&](array<int,3>t){sort(t.begin(),t.end());return (t[0]*q+t[1])*q+t[2];};
 vector<long long>M(q*q*q);for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++)cin>>M[id({a,b,c})];
 vector<array<int,5>>R(L);for(auto& u:R)for(auto& i:u)cin>>i;int p;cin>>p;
 vector<unsigned>G(p);for(auto& u:G)cin>>u;
 int y;cin>>y;vector<vector<int>> prof(y,vector<int>(L));for(auto&Z:prof)for(auto&i:Z)cin>>i;
 vector<W> V;set<vector<int>> seen;
 for(int a=1;a<A;a++){
    int b=A-a;
    if(max(a,b)>N)continue;
    int tail=a>=b?0:1;
    auto d=[&](int w){return (w>>tail&1)?max(a,b):min(a,b);};
    W K;K.wid={a,b};for(auto&C:R)K.cap.push_back(min(d(C[0]),d(C[1])));
    if(seen.insert(K.cap).second)V.push_back(K);
    if(a<b)continue;
    for(int i=0;i<p;i++){
       W K;K.wid={a,b};K.gauge=i;
       for(int j=0;j<L;j++)K.cap.push_back((G[i]>>j&1)?b:a);
       if(seen.insert(K.cap).second)V.push_back(K);
    }
 }
 std::sort(V.begin(),V.end(),[](auto&a,auto&b){return std::accumulate(a.cap.begin(),a.cap.end(),0)<std::accumulate(b.cap.begin(),b.cap.end(),0);});
 vector<W> V1;for(auto&Z:V){bool ok=true;for(auto&W:V1){bool dom=true;for(int i=0;i<L;i++)if(W.cap[i]>Z.cap[i]){dom=false;break;}if(dom){ok=false;break;}}if(ok)V1.push_back(Z);}V=std::move(V1);
 auto get=[&](int a,int b,int c){assert(min({a,b,c})>0&&max({a,b,c})<=N);return M[id({a,b,c})];};
 long long best=1LL<<55;array<int,4>row{},col{};int g0=0;long long options=0;
 for(int b0=1;b0<B-2;b0++)for(int b1=1;b1<B-b0-1;b1++)for(int b2=1;b2<B-b0-b1;b2++){
    int b3=B-b0-b1-b2;
    if(max({b0,b1,b2,b3})>N||b0<b1||b1<b2||b2<b3)continue;
    array<int,4> K={b0,b1,b2,b3};
    std::set<vector<int>> seenB;vector<int> T(L);
    for(int f=0;f<y;f++){
      for(int i=0;i<L;i++)T[i]=K[prof[f][i]];
      if(!seenB.insert(T).second)continue;
      for(auto&Z:V){
         options++;
         long long S=0;for(int i=0;i<L;i++){S+=get(Z.cap[i],T[i],R[i][4]);if(S>=best)break;}
         if(S<best){best=S;g0=Z.gauge;row=Z.wid;col=K;
           cout<<best<<" "<<row[0]<<" "<<row[1]<<" "<<g0;for(int x:col)cout<<" "<<x;cout<<" "<<f<<std::endl;
         }
      }
    }
 }
 cerr<<"options "<<options<<" unique A "<<V.size()<<"\n";
}
