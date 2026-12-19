#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <tuple>
#include <vector>
using U=std::uint64_t;
struct Group {
 int a,b;
 std::unordered_map<int,std::pair<int,int>> V;
};
int main(int argc,char** argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 int p; if(!(std::cin>>p))return 2; U budget=argc>1?std::stoull(argv[1]):1000000000ULL;
 std::vector<int> inv(p,0);inv[1]=1;for(int x=2;x<p;++x)inv[x]=p-U(p/x)*inv[p%x]%p;
 int i,j,n,loss,nplanes=0,prune=0,skipped=0;U tests=0;
 while(std::cin>>i>>j>>n>>loss){
   std::map<std::pair<int,int>,Group> M;
   for(int k=0;k<n;++k){int a,b,y,t;std::cin>>a>>b>>y>>t; auto& G=M[{a,b}]; G.a=a;G.b=b; auto& z=G.V[y]; if(!z.first)z.second=t; ++z.first;}
   int upper=0; std::vector<Group> G;G.reserve(M.size());
   for(auto &[key,g]:M){int h=0;for(auto &[b,k]:g.V)h=std::max(h,k.first);upper+=h;G.push_back(std::move(g));}
   ++nplanes;if(upper<=loss){++prune; continue;}
   int m=G.size();U cost=0;for(int a=0;a<m;++a)for(int b=0;b<a;++b)cost+=U(G[a].V.size())*G[b].V.size();if(cost>budget){++skipped;std::cerr<<"skipped "<<i<<" "<<j<<" "<<cost<<"\n";continue;}
   std::unordered_set<U> seen;
   std::vector<std::tuple<int,int,int>> candidates;
   for(int a=0;a<m;++a)for(int b=0;b<a;++b){
      int d=(U(G[a].a)*G[b].b+U(p)*p-U(G[a].b)*G[b].a)%p;if(!d)continue;int dv=inv[d];
      for(const auto &[z,t]:G[a].V)for(const auto &[w,u]:G[b].V){
         int x=U((U(z)*G[b].b+U(p)*p-U(w)*G[a].b)%p)*dv%p;
         int y=U((U(w)*G[a].a+U(p)*p-U(z)*G[b].a)%p)*dv%p;
         if(!seen.insert(U(x)*p+y).second)continue;
         ++tests;int count=0;
         for(const auto &q:G){int v=(U(q.a)*x+U(q.b)*y)%p;auto f=q.V.find(v);if(f!=q.V.end())count+=f->second.first;}
         if(count>loss)candidates.emplace_back(count,t.second,u.second);
      }
   }
   std::sort(candidates.rbegin(),candidates.rend());
   int k=0;for(auto [count,t,u]:candidates){std::cout<<i<<' '<<j<<' '<<count<<' '<<t<<' '<<u<<'\n';if(++k>=100)break;}
 }
 std::cerr<<"planes "<<nplanes<<" pruned "<<prune<<" budget_skips "<<skipped<<" intersections "<<tests<<"\n";
}
