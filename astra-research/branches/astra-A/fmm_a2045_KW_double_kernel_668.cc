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
struct P {int a,b;B m[2];array<int,2> count;};
int main(){
 int N;cin>>N;assert(N<=255);
 vector<array<array<int,6>,2>> T(N);
 for(auto &t:T)for(auto &h:t)for(int &x:h)cin>>x;
 vector<P> G;
 for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if((a^b)>b){
  P p{a,b,{B{},B{}},{0,0}};
  for(int j=0;j<N;j++)for(int h=0;h<2;h++){
   bool ok=true;for(int u:T[j][h])if(u&&u!=a&&u!=b&&u!=(a^b)){ok=false;break;}
   if(ok)p.m[h].add(j);
  }
  for(int h=0;h<2;h++)p.count[h]=p.m[h].weight();
  G.push_back(p);
 }
 vector<P>X=G,Y=G;
 sort(X.begin(),X.end(),[](auto p,auto q){return p.count[0]>q.count[0];});
 sort(Y.begin(),Y.end(),[](auto p,auto q){return p.count[1]>q.count[1];});
 priority_queue<array<int,5>,vector<array<int,5>>,greater<array<int,5>>> R;
 int evaluated=0,threshold=0;array<int,256>weight{};
 for(int x=0;x<256;x++)weight[x]=__builtin_parity(x);
 for(auto p:X){
  if(p.count[0]+Y[0].count[1]<threshold)break;
  for(auto q:Y){
   if(p.count[0]+q.count[1]<threshold)break;
   if(!( (weight[p.a&q.a]&weight[p.b&q.b])^(weight[p.a&q.b]&weight[p.b&q.a]) ))continue;
   ++evaluated;
   int z=(p.m[0]|q.m[1]).weight();if(z<threshold)continue;
   R.push({z,p.a,p.b,q.a,q.b});if(R.size()>100){R.pop();threshold=R.top()[0];}
  }
 }
 vector<array<int,5>> A;
 while(!R.empty()){A.push_back(R.top());R.pop();}
 reverse(A.begin(),A.end());
 cout<<G.size()<<" "<<evaluated<<" "<<X[0].count[0]<<" "<<Y[0].count[1]<<"\n";
 for(auto z:A)cout<<N-z[0]<<" "<<z[1]<<" "<<z[2]<<" "<<z[3]<<" "<<z[4]<<"\n";
}
