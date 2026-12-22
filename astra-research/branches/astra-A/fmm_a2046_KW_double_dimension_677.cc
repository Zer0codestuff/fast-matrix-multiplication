#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cassert>
#include <queue>
using namespace std;
using U=uint64_t;
struct B {array<U,4> v{};
 void add(int i){v[i>>6]|=1ULL<<(i&63);}
 int weight()const{return __builtin_popcountll(v[0])+__builtin_popcountll(v[1])+__builtin_popcountll(v[2])+__builtin_popcountll(v[3]);}
 B operator|(B z)const{for(int j=0;j<4;j++)z.v[j]|=v[j];return z;}
};
int ray(const int* v,int n){
 int x=0;for(int i=0;i<n;i++)if(v[i]){if(!x)x=v[i];else if(x!=v[i])return -1;}return x;
}
int main(){
 int N;cin>>N;assert(N<=255);
 vector<array<array<int,7>,3>> T(N);
 for(auto &t:T){for(int i=0;i<6;i++)cin>>t[0][i];for(int i=0;i<7;i++)cin>>t[1][i];for(int i=0;i<6;i++)cin>>t[2][i];}
 array<B,128>A{},C{};vector<array<B,128>> W(128);
 for(int j=0;j<N;j++){
  int x=ray(T[j][0].data(),6),y=ray(T[j][2].data(),6);
  if(x>0)A[x].add(j);
  else if(!x)for(int v=1;v<128;v++)A[v].add(j);
  if(y>0)C[y].add(j);
  else if(!y)for(int v=1;v<128;v++)C[v].add(j);
  for(int u=1;u<128;u++){
   int pivot=__builtin_ctz(u);
   array<int,7> V{};
   for(int i=0;i<7;i++){
    int x=T[j][1][i];if(x>>pivot&1)x^=u;
    for(;x;x&=x-1)V[__builtin_ctz(x)]|=1<<i;
   }
   int x=ray(V.data(),7);
   if(x>0)W[x][u].add(j);
   else if(!x)for(int v=1;v<128;v++)W[v][u].add(j);
  }
 }
 vector<int>I,J;for(int i=1;i<128;i++){I.push_back(i);J.push_back(i);}
 sort(I.begin(),I.end(),[&](int a,int b){return A[a].weight()>A[b].weight();});
 sort(J.begin(),J.end(),[&](int a,int b){return C[a].weight()>C[b].weight();});
 priority_queue<array<int,5>,vector<array<int,5>>,greater<array<int,5>>> R;
 uint64_t checked=0;int thresh=0,loose=0;
 for(int v=1;v<128;v++)for(int u=1;u<128;u++){
  int cap=W[v][u].weight();loose=max(loose,cap);
  if(cap+A[I[0]].weight()+C[J[0]].weight()<thresh)continue;
  for(int p:I)if(__builtin_parity(p&v)){
   auto x=W[v][u]|A[p];
   if(x.weight()+C[J[0]].weight()<thresh)break;
   for(int q:J)if(__builtin_parity(q&u)){
    int d0=x.weight()+C[q].weight();if(d0<thresh)break;
    ++checked;int d=(x|C[q]).weight();
    if(d<thresh)continue;
    R.push({d,p,v,u,q});if(R.size()>60){R.pop();thresh=R.top()[0];}
   }
  }
 }
 vector<array<int,5>> Z;while(!R.empty()){Z.push_back(R.top());R.pop();}
 reverse(Z.begin(),Z.end());
 cout<<checked<<" "<<A[I[0]].weight()<<" "<<loose<<" "<<C[J[0]].weight()<<"\n";
 for(auto z:Z)cout<<N-z[0]<<" "<<z[1]<<" "<<z[2]<<" "<<z[3]<<" "<<z[4]<<"\n";
}
