// Enumerate direction multiplicities attaining the tight r=14 Fano plane coverage.
#include <vector>
#include <array>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
using namespace std;
struct Problem{
 int n,planes;
 vector<int> V;
 vector<vector<int>> inc,where;
 vector<int> left,take;
 array<uint8_t,256> unsupported{},limit{};
 long long nodes=0,found=0,fail_weight=0,limit_nodes;
 bool stopped=false;
 Problem(int m):limit_nodes(m){}
 bool eligible(int t){
    for(int q:inc[t])if(left[q]==0)return false;
    return true;
 }
 bool low_bound_ok(int t){
    for(int x=1;x<256;x++)if(__builtin_parity(unsigned(V[t]&x))==0 && unsupported[x]>=limit[x])return false;
    return true;
 }
 void add(int v,int d){
   for(int q:inc[v])left[q]-=d;
   for(int x=1;x<256;x++)if(__builtin_parity(unsigned(V[v]&x))==0)unsupported[x]+=d;
   if(d==1)take.push_back(v);else{assert(take.back()==v);take.pop_back();}
 }
 void walk(){
    if(stopped)return;
    if(++nodes>limit_nodes){stopped=true;return;}
    if(take.size()==14){
       assert(all_of(left.begin(),left.end(),[](int x){return x==0;}));
       found++;if(found<=4){cout<<"solution";for(int v:take)cout<<' '<<V[v];cout<<'\n';cout.flush();}return;
    }
    int cell=-1,best=INT_MAX,need=0;vector<int> pool;
    for(int i=0;i<planes*7;i++)if(left[i]>0){
       vector<int> a;
       for(int t:where[i])if(eligible(t))a.push_back(t);
       if(a.empty())return;
       int z=int(a.size()),s=left[i]==2?z*(z+1)/2:z;
       if(s<best){best=s;cell=i;need=left[i];pool=a;if(s==1)break;}
    }
    assert(cell>=0);
    for(unsigned i=0;i<pool.size();i++){
       int a=pool[i];if(!low_bound_ok(a)){fail_weight++;continue;}
       add(a,1);
       if(need==1)walk();
       else for(unsigned j=i;j<pool.size();j++){
          int b=pool[j];
          if(!eligible(b)||!low_bound_ok(b)){fail_weight++;continue;}
          add(b,1);walk();add(b,-1);
       }
       add(a,-1);if(stopped)return;
    }
 }
 void read(){
    cin>>n>>planes;assert(n==89&&planes==16);
    for(int x=1;x<256;x++){int r;cin>>r;limit[x]=14-r;}
    where.assign(planes*7,{});left.assign(planes*7,2);
    inc.assign(n,{});V.resize(n);
    for(int i=0;i<n;i++){
      cin>>V[i];
      for(int j=0;j<planes;j++){int q;cin>>q;assert(1<=q&&q<=7);q=7*j+q-1;inc[i].push_back(q);where[q].push_back(i);}
    }
 }
};
int main(int argc,char**argv){
 Problem p(argc>1?stoi(argv[1]):1000000);p.read();p.walk();
 cout<<"nodes "<<p.nodes<<" feasible "<<p.found<<" rejected_by_rank "<<p.fail_weight<<" complete "<<(!p.stopped)<<"\n";
}
