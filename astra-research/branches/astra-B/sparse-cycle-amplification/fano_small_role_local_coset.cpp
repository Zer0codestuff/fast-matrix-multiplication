#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using P=array<int,4>;
int X[3][4]={{0,1,2,4},{0,8,16,32},{0,9,18,36}};
vector<P> partitions(){
 vector<P> a;
 for(int u=0;u<=1;++u)for(int v=0;v<=1+u;++v)for(int w=0;w<=1+max(u,v);++w)a.push_back({0,u,v,w});
 assert(a.size()==15);return a;
}
int main(){
 vector<P> ps=partitions();
 vector<array<int,3>> l;
 for(int a=0;a<15;++a)for(int b=0;b<15;++b)for(int c=0;c<15;++c){
   int Z[3]={a,b,c};
   uint64_t constraints=1;
   for(int j=0;j<3;++j)for(int i=0;i<4;++i)for(int h=i+1;h<4;++h)
    if(ps[Z[j]][i]==ps[Z[j]][h]){
      int x=X[j][i]^X[j][h];
      uint64_t newc=constraints;
      while(newc){int y=__builtin_ctzll(newc);newc&=newc-1;constraints|=1ull<<(x^y);}
    }
   bool good=true;
   for(int j=0;j<3;++j)for(int i=0;i<4;++i)for(int h=i+1;h<4;++h)
    if(ps[Z[j]][i]!=ps[Z[j]][h]&&((constraints>>(X[j][i]^X[j][h]))&1))good=false;
   if(good)l.push_back({a,b,c});
 }
 cout<<"{\"quotient_patterns\":"<<l.size()<<",\"answers\":[";
 for(int n=2;n<=4;++n){
  int minprod=1000;
  array<int,3> best{};
  array<int,3> bestp{};
  int besta=0,bestf=0;
  bool hit[17][17][17]={};
  for(int m=0;m<n*n*n*n;++m){
   int q=m;
   P U{};
   for(int i=0;i<4;++i){U[i]=i^(q%n);q/=n;}
   for(int F=0;F<4096;++F){
    P A{0,F&3,(F>>2)&3,(F>>4)&3};
    P B{0,(F>>6)&3,(F>>8)&3,(F>>10)&3};
    P C{};for(int u=1;u<4;++u)C[u]=u^A[u]^B[u];
    P V[3]={A,B,C};
    int L[3][15]={};
    for(int j=0;j<3;++j){
     for(int s=0;s<15;++s){
      int a[4]={},b[4]={};
      for(int z=0;z<4;++z){int c=ps[s][z];a[c]|=1<<V[j][z];b[c]|=1<<(V[j][z]^U[z]);}
      for(int t=0;t<4;++t)L[j][s]+=__builtin_popcount(a[t])*__builtin_popcount(b[t]);
     }
    }
    for(auto T:l){
      array<int,3> w{L[0][T[0]],L[1][T[1]],L[2][T[2]]};
      int val=w[0]*w[1]*w[2];
      if(val<minprod){minprod=val;best=w;besta=m;bestf=F;bestp=T;}
      if(w[0]>w[1])swap(w[0],w[1]);if(w[1]>w[2])swap(w[1],w[2]);if(w[0]>w[1])swap(w[0],w[1]);hit[w[0]][w[1]][w[2]]=true;
    }
   }
  }
  cout<<(n==2?"":",")<<"\n{\"active\":"<<n<<",\"min_prod\":"<<minprod<<",\"best_sizes\":["<<best[0]<<","<<best[1]<<","<<best[2]<<"],\"best_partition_indices\":["<<bestp[0]<<","<<bestp[1]<<","<<bestp[2]<<"],\"best_a_encoded\":"<<besta<<",\"best_f_encoded\":"<<bestf<<",\"pareto\":[";
  bool first=true;
  vector<array<int,3>> hist;
  for(int x=1;x<17;++x)for(int y=x;y<17;++y)for(int z=y;z<17;++z)if(hit[x][y][z])hist.push_back({x,y,z});
  for(auto &e:hist){
   auto v=e;
   bool dom=false;
   for(auto &e2:hist){auto w=e2;if(w!=v&&w[0]<=v[0]&&w[1]<=v[1]&&w[2]<=v[2]){dom=true;break;}}
   if(!dom){cout<<(first?"":",")<<"["<<v[0]<<","<<v[1]<<","<<v[2]<<"]";first=false;}
  }
  cout<<"]}";
 }
 cout<<"]}\n";
}
