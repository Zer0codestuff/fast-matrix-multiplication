#include <cstdio>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <functional>
#include <fstream>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <map>
using U=uint64_t;
struct Term{int i;U a,b;};
template<size_t N>bool add(U x,std::array<U,N>&v,int&r){
 while(x){int k=63-__builtin_clzll(x);if(!v[k]){v[k]=x;r++;return true;}x^=v[k];}return false;
}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 std::ifstream in(argv[1]);std::ofstream out(argv[2]);int n,mu=std::atoi(argv[3]);if(mu<6||mu>8)return 2;
 in>>n;
 for(int alpha=0;alpha<n;alpha++){
  int B,A,m;in>>B>>A>>m;std::vector<Term>T(m);for(auto&t:T)in>>t.i>>t.a>>t.b;
  std::map<int,std::set<std::vector<int>>> records;
  for(int z=0;z<2;z++){
   if(z)for(auto&t:T)std::swap(t.a,t.b);
   std::unordered_map<U,std::vector<int>>G;std::vector<U>V;
   for(int j=0;j<m;j++)G[T[j].a].push_back(j);
   for(auto&x:G)V.push_back(x.first);std::sort(V.begin(),V.end());
   std::set<std::vector<U>> Seen[4];long valid=0,raw=0,subsets=0;
   auto face=[&](std::vector<U>S,int rA){
    int q0=(rA==2?6:7);
    int q1=mu;int tot=0;
    for(U x:S)if(x){auto it=G.find(x);if(it!=G.end())tot+=it->second.size();}
    if(tot<q0)return;
    ++raw;
    std::sort(S.begin(),S.end());if(!Seen[rA].insert(S).second)return;
    ++valid;
    std::vector<std::pair<int,U>> W;
    for(U x:S)if(x){auto it=G.find(x);if(it!=G.end())for(int k:it->second)W.emplace_back(T[k].i,T[k].b);}
    std::sort(W.begin(),W.end());std::vector<int> C;
    for(int q=q0;q<=q1 && q<=tot;q++){
     int rB=q-rA-1;
     std::function<void(int,std::array<U,64>,int)> rec;
     rec=[&](int i,std::array<U,64> row,int r){
      if(r>rB)return;
      if(C.size()==size_t(q)){++subsets;records[q].insert(C);return;}
      if(W.size()-i+C.size()<size_t(q))return;
      for(int j=i;j<=int(W.size())-q+int(C.size());j++){
       auto S=row;int t=r;add(W[j].second,S,t);if(t>rB)continue;
       C.push_back(W[j].first);rec(j+1,S,t);C.pop_back();
      }
     };
     rec(0,{},0);
    }
   };
   for(int i=0;i<int(V.size());i++)for(int j=i+1;j<int(V.size());j++){
    U a=V[i],b=V[j],c=a^b;
    face({0,a,b,c},2); if(mu<7)continue;
    for(int k=j+1;k<int(V.size());k++)if(V[k]!=c){U t=V[k];face({0,a,b,c,t,t^a,t^b,t^c},3);}
   }
   printf("core %d axis %d role %d quotient lines %zu threshold planes %ld distinct %ld accepted subsets %ld\n",B,A,z,V.size(),raw,valid,subsets);fflush(stdout);
  }
  printf("RESULT %d %d",B,A);for(int q=6;q<=mu;q++)printf(" %d:%zu",q,records[q].size());puts("");fflush(stdout);
  for(auto&[q,S]:records)for(auto &Z:S){out<<B<<" "<<A<<" "<<q;for(int e:Z)out<<" "<<e;out<<"\n";}
 }
}
