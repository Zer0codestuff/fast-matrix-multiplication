#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <tuple>
using namespace std;
using u=uint64_t;
struct Q{unsigned id;int a,b;vector<int>P;};
int main(){
 int n,m;cin>>n;vector<u>W(n);for(u& x:W)cin>>x;
 cin>>m;
 vector<pair<int,int>> D;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(W[i]==W[j])D.emplace_back(i,j);
 unordered_map<u,vector<pair<int,int>>> P;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)P[W[i]^W[j]].emplace_back(i,j);
 unordered_map<u,vector<Q>> q3;
 vector<pair<u,Q>> q4;
 size_t counts[5]{},hits[5]{};
 auto emit=[&](const Q& X,const vector<int>& F){
   for(int j:F)if(binary_search(X.P.begin(),X.P.end(),j))return;
   vector<int>R=X.P;R.insert(R.end(),F.begin(),F.end());sort(R.begin(),R.end());
   if(R.size()!=9)abort();hits[F.size()]++;
   cout<<X.id<<' '<<X.a<<' '<<X.b;
   for(int j:R)cout<<' '<<j;cout<<'\n';
 };
 for(int k=0;k<m;k++){
    unsigned id;vector<int>S(5);cin>>id;for(int &x:S)cin>>x;
    for(auto[a,b]:D){
      vector<int>J=S;J.push_back(a);J.push_back(b);sort(J.begin(),J.end());J.erase(unique(J.begin(),J.end()),J.end());
      u z=W[a];for(int i:J)z^=W[i];
      int f=9-J.size();counts[f]++;
      Q X{id,a,b,J};
      if(f==2){
         auto it=P.find(z);if(it==P.end())continue;
         for(auto[i,j]:it->second)emit(X,{i,j});
      }else if(f==3)q3[z].push_back(move(X));
      else if(f==4)q4.emplace_back(z,move(X));
    }
 }
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
   u z=W[i]^W[j]^W[k];auto it=q3.find(z);if(it==q3.end())continue;
   for(const auto& X:it->second)emit(X,{i,j,k});
 }
 for(const auto&[z,X]:q4)for(auto&[q,A]:P){
    auto it=P.find(z^q);if(it==P.end())continue;
    for(auto[a,b]:A)for(auto[c,d]:it->second)if(b<c)emit(X,{a,b,c,d});
 }
 cerr<<"queries "<<counts[2]<<' '<<counts[3]<<' '<<counts[4]<<" results "<<hits[2]<<' '<<hits[3]<<' '<<hits[4]<<endl;
}
