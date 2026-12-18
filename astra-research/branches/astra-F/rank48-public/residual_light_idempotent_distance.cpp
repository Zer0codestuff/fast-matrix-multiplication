#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using u=uint64_t;
struct Lin{
 array<int,8> B{};int r=0;
 void add(int v){while(v){int k=31-__builtin_clz(v);if(B[k])v^=B[k];else{B[k]=v;r++;return;}}}
};
struct Task{
 array<int,256>M{};
 vector<int>P;
 vector<pair<int,int>>Free;
 array<int,8>A{};
 int d=0;long long tried=0;
 bool match(){
  tried++;Lin X,Y,Z;
  for(int i=0;i<d;i++){
   int a=M[A[i]],b=a^A[i];X.add(a);Y.add(b);Z.add(a);Z.add(b);
  }
  return X.r+Y.r==Z.r;
 }
 bool fill(int i){
  if(i==int(Free.size()))return match();
  auto [a,b]=Free[i];if(fill(i+1))return true;
  A[a]^=1<<b;bool q=fill(i+1);A[a]^=1<<b;return q;
 }
 bool piv(int i){
  if(int(P.size())==d){
   Free.clear();
   for(int a=0;a<d;a++)A[a]=1<<P[a];
   for(int a=0;a<d;a++)for(int b=P[a]+1;b<8;b++)if(find(P.begin(),P.end(),b)==P.end())Free.emplace_back(a,b);
   return fill(0);
  }
  for(int j=i;j<8;j++){P.push_back(j);bool z=piv(j+1);P.pop_back();if(z)return true;}
  return false;
 }
 int solve(u m,int lo){
  array<int,8>cols{};
  for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(m>>(8*i+j)&1)cols[j]|=1<<i;
  for(int i=1;i<256;i++){int j=__builtin_ctz(i);M[i]=M[i^(1<<j)]^cols[j];}
  for(d=8-lo;d>=0;d--)if(piv(0))return 8-d;
  return 8;
 }
};
int main(){
 int m,x,l;u v;
 while(cin>>m>>x>>l>>v){Task X;int r=X.solve(v,l);cout<<m<<" "<<x<<" "<<r<<" "<<X.tried<<"\n";}
}
