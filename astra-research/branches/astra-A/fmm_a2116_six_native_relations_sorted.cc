#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
struct Tri{uint64_t s; array<int,3> p;};
int main(){for(int h=0;h<3;h++){
 int n;cin>>n;vector<pair<int,uint64_t>> L(n);for(auto& x:L)cin>>x.first>>x.second;
 vector<Tri>T;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
  array<int,3>P{L[i].first,L[j].first,L[k].first};sort(P.begin(),P.end());
  if(P[0]!=P[1] && P[1]!=P[2])T.push_back({L[i].second^L[j].second^L[k].second,P});
 }
 sort(T.begin(),T.end(),[](auto&x,auto&y){return x.s<y.s;});
 set<array<int,6>> out;uint64_t nn=0;
 for(size_t i=0;i<T.size();){size_t j=i+1;while(j<T.size() && T[j].s==T[i].s)j++;
  for(size_t a=i;a<j;a++)for(size_t b=a+1;b<j;b++){
   array<int,6> P;copy(T[a].p.begin(),T[a].p.end(),P.begin());copy(T[b].p.begin(),T[b].p.end(),P.begin()+3);
   sort(P.begin(),P.end());if(adjacent_find(P.begin(),P.end())==P.end()){nn++;out.insert(P);}
  }i=j;
 }
 cerr<<h<<' '<<T.size()<<' '<<out.size()<<' '<<nn<<'\n';
 for(auto& P:out){cout<<h;for(auto p:P)cout<<' '<<p;cout<<'\n';}
}}
