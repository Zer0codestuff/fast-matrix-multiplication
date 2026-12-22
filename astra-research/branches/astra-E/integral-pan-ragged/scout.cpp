#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
struct M{array<int,3> vars{}; int degree{},coef{};};
int main(int argc,char**argv){
 int cap=atoi(argv[1]);int terms;cin>>terms;
 vector<M> Q;
 for(int k=0;k<terms;++k){M P;for(int a=0;a<7;++a){int t;cin>>t;for(int s=0;s<t;++s)P.vars[P.degree++]=4*a+s;}cin>>P.coef;Q.push_back(P);}
 long long num=0;
 for(int a=4;a<=cap;++a)for(int b=a;b<=cap;++b)for(int c=a;c<=cap;++c){
  int best=numeric_limits<int>::max(),nest=-1;
  array<int,7> V{},J{};
  auto score=[&](auto v){
   int F[28];for(int i=0;i<7;++i)for(int j=0;j<4;++j)F[4*i+j]=v[i]-j;
   int t=0;
   for(auto r:Q){
     if(r.degree==3)t+=r.coef*F[r.vars[0]]*F[r.vars[1]]*F[r.vars[2]];
     else if(r.degree==2)t+=r.coef*F[r.vars[0]]*F[r.vars[1]];
     else t+=r.coef*F[r.vars[0]];
   }
   assert(t%6==0);
   return t/6;
  };
  if(b<=c)J={0,0,0,c-b,0,b-a,a};else J={0,b-c,0,0,0,c-a,a};
  nest=score(J);
  for(int t=0;t<=a;++t)for(int u=0;u<=min(a,b)-t;++u)
   for(int v=0;v<=min(a-u,c)-t;++v)
    for(int w=0;w<=min(b-u,c-v)-t;++w){
      array<int,7> P={a-u-v-t,b-u-w-t,u,c-v-w-t,v,w,t};
      int z=score(P);++num;if(z<best){best=z;V=P;}
    }
  cout<<a<<","<<b<<","<<c<<","<<best<<","<<nest;
  for(int x:V)cout<<","<<x;
  cout<<"\n";
 }
 cerr<<num<<" profiles\n";
}
