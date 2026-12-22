#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int,4>;
int main(){
 vector<P> X{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}};
 int p[4]={1,3,9,27};
 for(int q=0;q<4;++q)for(int i=1;i<p[3-q];++i){
  P v{};v[q]=1;
  for(int j=q+1;j<4;++j)v[j]=i/p[j-q-1]%3;
  X.push_back(v);
 }
 assert(X.size()==40);
 array<array<int,40>,3> move{};
 for(int t=0;t<3;++t)for(int z=0;z<40;++z){
  P x=X[z];
  if(t==0)x[0]=(x[0]+x[1])%3;
  if(t==1)rotate(x.begin(),x.begin()+1,x.end());
  if(t==2)x[0]=(2*x[0])%3;
  if(*find_if(x.begin(),x.end(),[](int a){return a;})==2)
   for(int &a:x)a=2*a%3;
  move[t][z]=find(X.begin(),X.end(),x)-X.begin(); assert(move[t][z]<40);
 }
 array<array<array<uint64_t,1024>,4>,3> lut{};
 for(int t=0;t<3;++t)for(int j=0;j<4;++j)for(int q=0;q<1024;++q)for(int i=0;i<10;++i)
  if((q>>i)&1)lut[t][j][q]|=1ull<<move[t][j*10+i];
 auto apply=[&](int t,uint64_t m){
  return lut[t][0][m&1023]|lut[t][1][(m>>10)&1023]|lut[t][2][(m>>20)&1023]|lut[t][3][m>>30];
 };
 ifstream in("PRIVATE-WIDTH3-EXCESS4-F3-MASKS.txt");
 vector<uint64_t> rows;uint64_t m=0;
 while(in>>m)rows.push_back((m<<4)|15);
 unordered_set<uint64_t> todo(rows.begin(),rows.end());
 vector<array<uint64_t,3>> summ;
 for(auto a:rows)if(todo.count(a)){
  unordered_set<uint64_t> orbit{a};
  vector<uint64_t> queue{a};
  uint64_t ct=0;
  for(size_t j=0;j<queue.size();++j){
   auto v=queue[j];
   if((v&15)==15){
    assert(todo.erase(v)==1);
    ct++;
   }
   for(int t=0;t<3;++t){uint64_t q=apply(t,v);if(orbit.insert(q).second)queue.push_back(q);}
  }
  summ.push_back({a>>4,orbit.size(),ct});
 }
 assert(todo.empty());
 cout<<"{\n\"orbits\":[";
 for(size_t j=0;j<summ.size();++j){
  auto v=summ[j];cout<<(j?",\n":"\n")<<"["<<v[0]<<","<<__builtin_popcountll(v[0])<<","<<v[1]<<","<<v[2]<<"]";
 }
 cout<<"\n]}\n";
}
