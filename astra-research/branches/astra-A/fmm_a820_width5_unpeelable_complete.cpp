#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <functional>
using U=uint64_t;
struct X{int id;std::array<U,3>v;};
int main(){
 int n,m;std::cin>>n>>m;assert(n==299);std::vector<X>T(n);std::map<int,int>index;
 for(int i=0;i<n;++i){auto&t=T[i];std::cin>>t.id>>t.v[0]>>t.v[1]>>t.v[2];index[t.id]=i;}
 std::vector<std::vector<int>>M(m);
 for(auto &t:M){int h;std::cin>>h;assert(h<=5);t.resize(h);for(auto&j:t){int q;std::cin>>q;j=index.at(q);}}
 std::set<std::array<int,5>>solutions;long test=0;
 for(auto&K:M){
  std::array<int,5>S{};
  for(int j=0;j<int(K.size());++j)S[j]=K[j];
  std::function<void(int,int)> gen=[&](int size,int p){
   if(size<5){
    for(int j=p;j<n;++j)if(std::find(K.begin(),K.end(),j)==K.end()){S[size]=j;gen(size+1,j+1);}
    return;
   }
   ++test;
   for(int i=K.size();i<5;++i){
    int r=0;
    for(int q=0;q<3;++q){
     U target=T[S[i]].v[q];bool ok=!target;
     if(!ok){
      std::array<U,16> x{};int mm=1;
      for(int j=0;j<5&&!ok;++j)if(j!=i){
       U a=T[S[j]].v[q];
       for(int l=0;l<mm;++l){x[mm+l]=x[l]^a;if(x[mm+l]==target){ok=true;break;}}
       mm*=2;
      }
     }
     if(ok)++r;
    }
    if(r<2)return;
   }
   std::array<int,5>Q;for(int i=0;i<5;++i)Q[i]=T[S[i]].id;
   std::sort(Q.begin(),Q.end());solutions.insert(Q);
  };
  gen(K.size(),0);
 }
 std::cout<<"checked "<<test<<" minimal-root extensions; exact unpeelable "<<solutions.size()<<"\n";
 for(auto&x:solutions){for(int i:x)std::cout<<i<<' ';std::cout<<"\n";}
}
