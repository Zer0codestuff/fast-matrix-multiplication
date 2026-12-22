#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using V=std::vector<int>;
bool dfs(const std::vector<unsigned>& rs,const std::vector<unsigned>& cs,int n,int v,int side,unsigned seenR,unsigned seenC,int steps){
 if(steps==2*n) return (cs[v]&1u)!=0;
 unsigned avail=(side?cs[v]&~seenR:rs[v]&~seenC);
 while(avail){
  int u=__builtin_ctz(avail);avail&=avail-1;
  if(side?dfs(rs,cs,n,u,0,seenR|(1u<<u),seenC,steps+1):dfs(rs,cs,n,u,1,seenR,seenC|(1u<<u),steps+1))return true;
 }
 return false;
}
void make(int n,int bound,V& a,std::vector<V>& L){
 if((int)a.size()==n){L.push_back(a);return;}
 for(int j=a.back()+1;j<=bound-(n-(int)a.size()-1);++j){
  a.push_back(j);make(n,bound,a,L);a.pop_back();
 }
}
int main(int argc,char**argv){
 int n=std::stoi(argv[1]);int budget=std::stoi(argv[2])-1;
 V a{0};std::vector<V> all;make(n,budget-2-(n-1),a,all);
 uint64_t tests=0,passed=0,maxe=0;
 for(const V& A:all)for(const V& B:all){
  int room=budget-A.back()-B.back();if(room<2)continue;
  if(B<A)continue;
  std::array<unsigned,128> count{};
  for(int x:A)for(int y:B)++count[x+y+32];
  for(int d=1;d<=room/2;++d){
   ++tests;
   std::vector<unsigned> rs(n),cs(n);unsigned e=0;
   for(int i=0;i<n;++i)for(int j=0;j<n;++j){
    int k=A[i]+B[j]+32;
    if(count[k]==1&&!count[k-d]&&!count[k+d]){
     rs[i]|=1u<<j;cs[j]|=1u<<i;++e;
    }
   }
   maxe=std::max<uint64_t>(e,maxe);
   if(e<2*n)continue;
   if(std::any_of(rs.begin(),rs.end(),[](unsigned x){return __builtin_popcount(x)<2;}))continue;
   if(std::any_of(cs.begin(),cs.end(),[](unsigned x){return __builtin_popcount(x)<2;}))continue;
   ++passed;
   if(!dfs(rs,cs,n,0,0,1,0,1))continue;
   std::cout<<"match n="<<n<<" terms="<<A.back()+B.back()+2*d+1<<" d="<<d<<" A ";
   for(int x:A)std::cout<<x<<",";
   std::cout<<" B ";for(int y:B)std::cout<<y<<",";
   std::cout<<" masks ";for(auto m:rs)std::cout<<m<<",";
   std::cout<<"\n";
   return 0;
  }
 }
 std::cout<<"done n="<<n<<" budget="<<budget+1<<" exponent tests="<<tests<<" eligible min degree="<<passed<<" maxUniqueEdges="<<maxe<<"\n";
}
