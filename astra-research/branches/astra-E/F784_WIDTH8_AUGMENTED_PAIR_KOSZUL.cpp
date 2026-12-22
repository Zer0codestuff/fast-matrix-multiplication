#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <map>
#include <unordered_map>
#include <numeric>
using namespace std;
struct W {int a,b,c;};
int p=101;
int inv(int x){int o=1;for(int e=p-2;e;e/=2,x=x*x%p)if(e%2)o=o*x%p;return o;}
int rk(vector<vector<pair<int,int>>> &C){
 map<int,vector<pair<int,int>>> B;
 for(auto &c:C){
   map<int,int> u;
   for(auto [i,v]:c){int q=(u[i]+v+p)%p;if(q)u[i]=q;else u.erase(i);}
   while(!u.empty()){
      auto [i,a]=*u.begin();
      auto k=B.find(i);
      if(k==B.end()){
         int iv=inv(a);
         vector<pair<int,int>> w;
         for(auto [j,x]:u)w.emplace_back(j,x*iv%p);
         B.emplace(i,move(w));break;
      }
      for(auto [j,b]:k->second){int w=(u[j]+p-(a*b%p))%p;if(w)u[j]=w;else u.erase(j);}
   }
 }
 return (int)B.size();
}
int run(const vector<int> &R,const vector<int> &S,const vector<W> &A,int k,int leg){
 vector<int> wg,ws;
 int d=0;
 for(int i=0;i<8;i++){for(int j=0;j<R[i];j++)wg.push_back(i);for(int j=0;j<S[i];j++)ws.push_back(i);}
 vector<vector<W>> G(ws.size());
 for(auto e:A)G[e.b].push_back(e);
 unordered_map<int,vector<vector<pair<int,int>>>> groups;
 vector<vector<int>> idx;
 for(int j=0;j<(int)wg.size();j++)if(k==1)idx.push_back({j});else for(int l=j+1;l<(int)wg.size();l++)idx.push_back({j,l});
 int part[8];part[0]=1;for(int i=1;i<8;i++)part[i]=part[i-1]*5;
 for(int i=0;i<(int)ws.size();i++)for(const auto &z:idx){
    int code=part[ws[i]];for(auto u:z)code+=part[wg[u]];
    vector<pair<int,int>> H;
    for(auto e:G[i]){
       bool clash=false;int sign=1;
       vector<int> is=z;
       for(int u:z){if(u==e.c)clash=true;if(u<e.c)sign=-sign;}
       if(clash)continue;
       is.push_back(e.c);sort(is.begin(),is.end());
       int row=e.a;for(int j:is)row=row*32+j;
       H.emplace_back(row,sign);
    }
    if(!H.empty())groups[code].push_back(move(H));
 }
 int r=0;for(auto &[mask,group]:groups)r+=rk(group);
 return r;
}
int main(int argc,char**argv){
 p=argc>1?atoi(argv[1]):101;
 int m;cin>>m;
 for(int i=0;i<m;i++){
   int a,b,N;vector<int>R(8),S(8);cin>>a>>b;for(auto& x:R)cin>>x;for(auto& x:S)cin>>x;cin>>N;
   vector<W>A(N),B;for(auto& q:A)cin>>q.a>>q.b>>q.c;
   for(auto q:A)B.push_back({q.a,q.c,q.b});
   int L1=run(R,S,A,1,0),R1=run(S,R,B,1,1);
   int L2=run(R,S,A,2,0),R2=run(S,R,B,2,1);
   cout<<a<<" "<<b<<" "<<L1<<" "<<R1<<" "<<L2<<" "<<R2<<endl;
 }
}
