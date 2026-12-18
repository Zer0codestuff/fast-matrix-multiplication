#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <functional>
#include <iostream>
#include <string>
#include <vector>
using F=std::array<int,3>;
struct P { int n=0,s=0,x=0,y=0; }; // permanent provenance node
int main(int argc,char** argv){
 int N=std::stoi(argv[1]); bool pad=argc>2&&std::string(argv[2])=="pad";
 int S=N+1; auto id=[S](int a,int b,int c){F f{a,b,c};std::sort(f.begin(),f.end());return (f[0]*S+f[1])*S+f[2];};
 auto unpack=[S](int k){return F{k/(S*S),k/S%S,k%S};};
 std::vector<int> d(S*S*S),pid(d.size());std::vector<std::vector<int>> factors(S);
 for(int i=1;i<=N;i++)for(int j=1;j<=i;j++)if(i%j==0)factors[i].push_back(j);
 std::vector<F> fs; int k;
 std::vector<P> nodes{{}};
 auto set=[&](int t,int n,int s,int x,int y){d[t]=n;pid[t]=nodes.size();nodes.push_back({t,s,x,y});};
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){
  fs.push_back({a,b,c}); k=id(a,b,c);set(k,a*b*c,0,0,0);
 }
 int a,b,c,n,s;
 while(std::cin>>a>>b>>c>>n>>s){
  assert(std::min({a,b,c,n,s})>=1);
  if(std::max({a,b,c})>N&&!pad)continue;
  k=id(std::min(a,N),std::min(b,N),std::min(c,N));
  if(n<d[k])set(k,n,s,0,0);
 }
 int rounds=0; bool changed=true;
 while(changed){
  ++rounds; changed=false;
  for(auto q:fs){
   auto [a,b,c]=q; k=id(a,b,c);
   auto try1=[&](F f){
    int u=id(f[0],f[1],f[2]);if(d[u]<d[k]){set(k,d[u],-1,pid[u],0);changed=true;}
   };
   auto try2=[&](F f,F g,bool mul){
    int u=id(f[0],f[1],f[2]), v=id(g[0],g[1],g[2]);
    int t=mul?d[u]*d[v]:d[u]+d[v];if(t<d[k]){set(k,t,mul?-3:-2,pid[u],pid[v]);changed=true;}
   };
   for(int j=0;j<3;j++){
    if(q[j]<N){F f=q;f[j]++;try1(f);}
    for(int h=1;h*2<=q[j];h++){F f=q,g=q;f[j]=h;g[j]-=h;try2(f,g,false);}
   }
   for(int x:factors[a])for(int y:factors[b])for(int z:factors[c]){
    int h=x*y*z;if(h==1||1LL*h*h>a*b*c)continue;
    try2(F{x,y,z},F{a/x,b/y,c/z},true);
   }
  }
 }
 if(argc>3&&std::string(argv[3])=="allranks"){
  std::cout<<"[";
  bool first=true;
  for(F f:fs){auto [a,b,c]=f;if(!first)std::cout<<",";first=false;
    std::cout<<"["<<a<<","<<b<<","<<c<<","<<d[id(a,b,c)]<<"]";
  }
  std::cout<<"]\n";return 0;
 }
 std::function<void(int)> show=[&](int j){auto [t,s,x,y]=nodes[j];auto [a,b,c]=unpack(t);
  std::cout<<"["<<a<<","<<b<<","<<c<<","<<s;
  if(x){std::cout<<",";show(x);}if(y){std::cout<<",";show(y);}std::cout<<"]";
 };
 std::cout<<"{\"rounds\":"<<rounds<<",\"rows\":[";
 bool first=true;
 std::vector<F> goals; for(int j=3;j<argc;j++){F f; if(std::sscanf(argv[j],"%dx%dx%d",&f[0],&f[1],&f[2])!=3)return 2;goals.push_back(f);}
 if(goals.empty())goals={F{29,34,34},F{31,36,36},F{33,38,38},F{7,7,9},F{27,32,32},F{13,14,14}};
 for(F f:goals){
  if(N<f[2])continue;
  int p=id(f[0],f[1],f[2]);if(!first)std::cout<<",";first=false;
  std::cout<<"["<<d[p]<<",";show(pid[p]);std::cout<<"]";
 }
 std::cout<<"]}\n";
}
