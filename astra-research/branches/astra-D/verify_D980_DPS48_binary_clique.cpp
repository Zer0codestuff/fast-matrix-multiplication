#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using B=vector<uint64_t>;
vector<B>N;
vector<int>stack0,solution;
uint64_t nodes;
int goal;
int count(B const&p){int n=0;for(auto u:p)n+=__builtin_popcountll(u);return n;}
void drop(B&p,int i){p[i>>6]&=~(1ULL<<(i&63));}
bool use(B const&p,int i){return (p[i>>6]>>(i&63)&1);}
int first(B const&p){for(unsigned i=0;i<p.size();i++)if(p[i])return 64*i+__builtin_ctzll(p[i]);return -1;}
void color(B p,vector<int>&v,vector<int>&c){
 int k=0;
 while(first(p)>=0){
  k++;B q=p;
  for(int i;(i=first(q))>=0;){
   v.push_back(i);c.push_back(k);drop(p,i);drop(q,i);
   for(unsigned j=0;j<q.size();j++)q[j]&=~N[i][j];
  }
 }
}
bool dfs(B p,int r){
 ++nodes;
 if(r==goal){solution=stack0;return true;}
 if(r+count(p)<goal)return false;
 vector<int>v,c;color(p,v,c);
 for(int j=int(v.size())-1;j>=0;j--){
  if(r+c[j]<goal)return false;
  int i=v[j];assert(use(p,i));
  B q=p;for(unsigned k=0;k<q.size();k++)q[k]&=N[i][k];
  stack0.push_back(i);
  if(dfs(q,r+1))return true;
  stack0.pop_back();
  drop(p,i);
 }
 return false;
}
int main(int argc,char**argv){
 ifstream in(argv[1],ios::binary);goal=atoi(argv[2]);
 uint32_t n=0;in.read((char*)&n,4);assert(n>0&&n<=25000);
 int w=(n+63)/64;int d=(n+7)/8;
 N.assign(n,B(w));vector<int>V(n);
 for(unsigned i=0;i<n;i++){in.read((char*)N[i].data(),d);V[i]=i;}
 uint64_t e=0;
 for(unsigned i=0;i<n;i++){
  e+=count(N[i]);assert(!use(N[i],i));
  for(unsigned j=0;j<i;j++)assert(use(N[i],j)==use(N[j],i));
 }
 cout<<"n "<<n<<" edges "<<e/2<<" target "<<goal<<endl;
 // Exact degeneracy deletion; only later vertices are searched at each root.
 B P(w);for(unsigned i=0;i<n;i++)P[i>>6]|=1ULL<<(i&63);
 bool done=false;
 sort(V.begin(),V.end(),[](int i,int j){int x=count(N[i]),y=count(N[j]);return x==y?i<j:x<y;});
 auto t=chrono::steady_clock::now();
 for(int i:V){
  B q=P;for(int j=0;j<w;j++)q[j]&=N[i][j];
  stack0={i};
  if(dfs(q,1)){done=true;break;}
  drop(P,i);
 }
 cout<<(done?"found":"none")<<" nodes "<<nodes<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 for(int i:solution)cout<<i<<" ";cout<<endl;
}
