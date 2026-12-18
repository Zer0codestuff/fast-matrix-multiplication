#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <tuple>
#include <vector>
#include <climits>
using namespace std;
struct Search{
 int rel,depth_limit=7,output_limit;
 long long limit,nodes=0,found=0;
 vector<int>b[8];array<int,128>lower{};
 array<int,7>take{};array<int,128>A{},w{};
 int k=0;
 Search(int l,long long lim,int n):rel(l),output_limit(n),limit(lim){
  for(int x=0;x<128;x++){
   int u=__builtin_popcount(unsigned(x&((1<<(rel-1))-1)));
   w[x]=__builtin_popcount(unsigned(x))+(u&1);
  }
  for(int i=0;i<7;i++)for(int x=1;x<128;x++)if(lower[x]<=w[1<<i])b[i].push_back(x);
 }
 bool walk(int d){
  if(found>=output_limit||++nodes>limit)return true;
  if(d==7){
   ++found;cout<<"basis";
   for(int x:take)cout<<" "<<x;cout<<"\n";cout.flush();return false;
  }
  int need=w[1<<d];
  for(int v=1;v<128;v++){
   if(d>0 && d!=rel-1 && v<=take[d-1])continue;
   if(lower[v]>need)continue;
   bool good=true;
   for(int t=0;t<(1<<d);t++){
    int u=v^A[t];
    if(!u||lower[u]>w[t+(1<<d)]){good=false;break;}
    A[t+(1<<d)]=u;
   }
   if(!good)continue;
   take[d]=v;if(walk(d+1))return true;
  }
  return false;
 }
};
int main(int argc,char**argv){
 int l=argc>1?stoi(argv[1]):8;long long n=argc>2?stoll(argv[2]):10000000;
 int q=argc>3?stoi(argv[3]):300;Search S(l,n,q);
 for(int i=0;i<128;i++)cin>>S.lower[i];
 S.A[0]=0;
 bool stopped=S.walk(0);
 cout<<"relation "<<l<<" nodes "<<S.nodes<<" found "<<S.found<<" complete "<<(!stopped)<<"\n";
}
