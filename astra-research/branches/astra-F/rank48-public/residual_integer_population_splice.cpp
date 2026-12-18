#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <cstdlib>
using namespace std;
using u=uint64_t;
struct T{array<int,8>a,b,c;};
using S=vector<T>;
struct Entry{uint32_t mask;uint16_t cell;uint8_t size;};
vector<S>P;vector<vector<u>>H;
unordered_map<u,Entry>Q;
array<u,512>W;
mt19937_64 rng(727176315);
u hashterm(const T&t){
 u h=0;
 for(int i=0;i<8;i++)if(t.a[i])for(int j=0;j<8;j++)if(t.b[j])for(int k=0;k<8;k++)if(t.c[k]){
  int x=t.a[i]*t.b[j]*t.c[k];
  h+=W[64*i+8*j+k]*u(x);
 }
 return h;
}
vector<int> eval(const S&S1,int mask){
 vector<int>R(512);
 for(int n=0;n<int(S1.size());n++)if(mask>>n&1){
  const auto&t=S1[n];
  for(int i=0;i<8;i++)if(t.a[i])for(int j=0;j<8;j++)if(t.b[j])for(int k=0;k<8;k++)if(t.c[k])
    R[64*i+8*j+k]+=t.a[i]*t.b[j]*t.c[k];
 }
 return R;
}
void prt(const T&t){
 for(auto x:t.a)cout<<x<<" ";cout<<"| ";
 for(auto x:t.b)cout<<x<<" ";cout<<"| ";
 for(auto x:t.c)cout<<x<<" ";cout<<"\n";
}
unsigned long long ties=0,probes=0;
void scan(int p,int pivot,int budget,uint32_t mask,int sz,u h){
 if(sz){
  probes++;
  Entry A={mask,uint16_t(p),uint8_t(sz)};
  auto [it,inserted]=Q.insert({h,A});
  if(!inserted){
   auto B=it->second;
   if(B.size!=sz){
    if(eval(P[A.cell],A.mask)==eval(P[B.cell],B.mask)){
     if(A.size<B.size)swap(A,B);
     S S0;
     for(int i=0;i<int(P[A.cell].size());i++)if(!(A.mask>>i&1))S0.push_back(P[A.cell][i]);
     for(int i=0;i<int(P[B.cell].size());i++)if(B.mask>>i&1)S0.push_back(P[B.cell][i]);
     assert(eval(S0,(1<<S0.size())-1)==eval(P[A.cell],(1<<P[A.cell].size())-1));
     cout<<"VERIFIED splice rank "<<S0.size()<<" larger cell "<<A.cell<<" mask "<<A.mask<<" smaller cell "<<B.cell<<" mask "<<B.mask<<"\n";
     for(const auto&t:S0)prt(t);cout.flush();exit(0);
    }
   }else ++ties;
  }
 }
 if(!budget)return;
 for(int i=pivot;i<int(P[p].size());i++)scan(p,i+1,budget-1,mask|(1u<<i),sz+1,h+H[p][i]);
}
int main(int argc,char**argv){
 for(auto&v:W)v=rng();
 int budget=argc>1?stoi(argv[1]):7;int n;
 while(cin>>n){
  S Z(n);
  for(auto&t:Z){
   for(int &x:t.a)cin>>x;
   for(int &x:t.b)cin>>x;
   for(int &x:t.c)cin>>x;
  }
  vector<u>A;for(const auto&t:Z)A.push_back(hashterm(t));
  P.push_back(Z);H.push_back(A);
 }
 assert(!P.empty());
 auto v=eval(P[0],(1<<P[0].size())-1);
 for(auto &Z:P)assert(eval(Z,(1<<Z.size())-1)==v);
 Q.reserve(P.size()*size_t(budget<7?23000:64000));
 for(int i=0;i<int(P.size());i++)scan(i,0,budget,0,0,0);
 cout<<"splice search closed with no match: "<<P.size()<<" cells, "<<probes<<" probes, "<<Q.size()<<" distinct hashes, "<<ties<<" ties.\n";
}
