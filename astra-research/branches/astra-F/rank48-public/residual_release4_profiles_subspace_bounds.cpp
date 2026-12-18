#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
struct P{
 vector<array<int,256>>T;
 int d=0;
 vector<int> p;
 vector<pair<int,int>> freev;
 array<int,8>A{};
 vector<int> maxvalue,ranks_eq;
 vector<array<int,8>>examp;
 long long n=0;
 void produce(){
  ++n;
  array<int,256>B{};for(int z=1;z<(1<<d);z++){int i=__builtin_ctz(z);B[z]=B[z^(1<<i)]^A[i];}
  for(unsigned i=0;i<T.size();i++){
   int s=0;for(int j=1;j<(1<<d);j++)s+=T[i][B[j]];
   if(s==16*(1<<(d-1)))ranks_eq[i]++;
   if(s>maxvalue[i]){maxvalue[i]=s;examp[i]=A;}
  }
 }
 void expand(int i){
  if(i==int(freev.size())){produce();return;}
  auto [j,b]=freev[i];
  expand(i+1);A[j]^=1<<b;expand(i+1);A[j]^=1<<b;
 }
 void piv(int i){
  if((int)p.size()==d){
   freev.clear();
   for(int a=0;a<d;a++)A[a]=1<<p[a];
   for(int a=0;a<d;a++)for(int b=p[a]+1;b<8;b++)if(find(p.begin(),p.end(),b)==p.end())freev.emplace_back(a,b);
   expand(0);return;
  }
  for(int j=i;j<8;j++){p.push_back(j);piv(j+1);p.pop_back();}
 }
 void run(){
  for(d=2;d<=7;d++){
   n=0;maxvalue=vector<int>(T.size(),0);ranks_eq=vector<int>(T.size(),0);examp.resize(T.size());piv(0);
   cout<<"dim "<<d<<" count "<<n<<" cap "<<16*(1<<(d-1))<<"\n";
   for(unsigned i=0;i<T.size();i++){
    cout<<i<<" max "<<maxvalue[i]<<" equality "<<ranks_eq[i]<<" witness basis";
    for(int j=0;j<d;j++)cout<<" "<<examp[i][j];cout<<"\n";
   }
  }
 }
};
int main(){
 P X;int n;cin>>n;X.T.resize(n);
 for(auto & a:X.T)for(int &x:a)cin>>x;
 X.run();
}
