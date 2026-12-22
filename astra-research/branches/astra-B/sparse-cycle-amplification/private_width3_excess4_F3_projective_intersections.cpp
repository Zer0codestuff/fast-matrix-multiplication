#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
struct Row{
 uint64_t ok,a,b;
};
struct Basis{
 array<Row,36> m{};
 array<int,36> pick{};
 int r=0;
 void extend(Row v,int index,uint64_t S){
   uint64_t a=v.a&S,b=v.b&S;
   while(a||b){
     const int p=__builtin_ctzll(a|b);
     const bool pos=(a>>p)&1;
     auto q=m[p];
     if(!q.a&&!q.b){
       m[p]={0,pos?a:b,pos?b:a};
       pick[p]=index;
       r++;
       return;
     }
     if(pos)swap(q.a,q.b);
     const uint64_t a0=~(a|b),b0=~(q.a|q.b);
     uint64_t s1=(a0&q.a)|(a&b0)|(b&q.b);
     uint64_t s2=(a0&q.b)|(b&b0)|(a&q.a);
     a=s1;b=s2;
  }
 }
};
int main(){
 vector<Row> a;
 ifstream in("PRIVATE-WIDTH3-EXCESS4-F3-EXACT-ROWS.txt");
 Row row{};
 while(in>>row.ok>>row.a>>row.b)a.push_back(row);
 uint64_t y;
 vector<uint64_t> reps;
 ifstream is("PRIVATE-WIDTH3-EXCESS4-F3-EXACT-REPS.txt");
 while(is>>y)reps.push_back(y);
 vector<int> all;for(int u=0;u<int(a.size());++u)all.push_back(u);
 uint64_t answer=0;
 vector<int> winner;
 vector<array<uint64_t,5>> stats;
 uint64_t answer_nodes=0;
 for(auto root:reps){
   uint64_t calls=0, ubc=0,countprune=0;
   int maximum=0;
   unordered_set<uint64_t> have;
   auto f=[&](auto &self,uint64_t y,const vector<int>&ambient)->void{
      if(answer)return;
      if(!have.insert(y).second)return;
      calls++;
      vector<int> relevant;
      Basis b,upper;
      vector<uint64_t> next;
      for(int u:ambient){
        const auto row=a[u];
        const uint64_t z=y&row.ok;
        if(__builtin_popcountll(z)<11)continue;
        if(!((row.a|row.b)&z))continue;
        relevant.push_back(u);
        if(upper.r<11)upper.extend(row,u,y);
        if(z==y){b.extend(row,u,y);}
        else next.push_back(z);
      }
      maximum=max(maximum,b.r);
      if(b.r>=11){answer=y;for(int i=0;i<36;++i)if(b.m[i].a||b.m[i].b)winner.push_back(b.pick[i]);return;}
      if(relevant.size()<11){countprune++;return;}
      if(upper.r<11){ubc++;return;}
      sort(next.begin(),next.end());
      next.erase(unique(next.begin(),next.end()),next.end());
      for(auto z:next)self(self,z,relevant);
   };
   f(f,root,all);
   stats.push_back({root,calls,countprune,ubc,uint64_t(maximum)});
   answer_nodes+=calls;
   if(answer)break;
 }
 cout<<"{\n\"answer\":"<<answer<<",\"nodes\":"<<answer_nodes<<",\n\"stats\":[";
 for(size_t j=0;j<stats.size();++j){auto a=stats[j];cout<<(j?",\n":"\n")<<"["<<a[0]<<","<<a[1]<<","<<a[2]<<","<<a[3]<<","<<a[4]<<"]";}
 cout<<"\n],\"witness\":[";
 for(size_t j=0;j<winner.size();++j){auto z=a[winner[j]];cout<<(j?",\n":"\n")<<"["<<z.ok<<","<<z.a<<","<<z.b<<"]";}
 cout<<"\n]}\n";
}
