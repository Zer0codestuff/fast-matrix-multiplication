#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
constexpr int d=8;
using W=std::array<int,d>;
int put(int64_t x,int p){auto y=x%p;return (int)(y<0?y+p:y);}
int powm(int a,int n,int p){int r=1;while(n){if(n&1)r=(int)((int64_t)r*a%p);a=(int)((int64_t)a*a%p);n>>=1;}return r;}
struct B{
  int rank=0;std::array<int,d> pos{};std::array<W,d> rv{};
  W norm(W x,int p)const{
    for(int k=0;k<rank;++k){
       int i=pos[k],c=x[i];if(c)for(int j=i;j<d;++j)x[j]=put((int64_t)x[j]-(int64_t)c*rv[k][j],p);
    }return x;
  }
  bool has(W x,int p)const {x=norm(x,p);return std::all_of(x.begin(),x.end(),[](int q){return q==0;});}
  bool in(W x,int p){
    x=norm(x,p);int i=0;while(i<d&&!x[i])++i;if(i==d)return false;
    int a=powm(x[i],p-2,p);for(int j=i;j<d;++j)x[j]=(int)((int64_t)x[j]*a%p);
    pos[rank]=i;rv[rank++]=x;return true;
  }
};
int main(int argc,char**argv){
 try{
   if(argc!=4)throw std::runtime_error("input output max_ms");
   int bound=std::stoi(argv[3]);if(bound<100||bound>90000)throw std::runtime_error("bound");
   std::ifstream f(argv[1]);int p,N,Q,S;f>>p>>N>>Q>>S;
   if(!f||N<1||N>1000||Q<0||S<5||S>7)throw std::runtime_error("header");
   std::vector<W>X(N),Y(N);
   for(auto&w:X)for(auto&u:w)f>>u;
   for(auto&w:Y)for(auto&u:w)f>>u;
   auto start=std::chrono::steady_clock::now();
   auto expired=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count()>=bound;};
   std::set<std::vector<int>> out;
   uint64_t visits=0;bool complete=true;
   for(int q=0;q<Q&&complete;++q){
      int t;f>>t;std::vector<int>I(t);for(auto&u:I)f>>u;
      if(t>S)continue;
      std::vector<bool>orig(N);B a,b;
      for(int u:I){a.in(X[u],p);b.in(Y[u],p);orig[u]=true;}
      if(a.rank+b.rank>S+1)continue;
      std::function<void(B,B,int)> dfs=[&](B x,B y,int j){
        if(!complete)return;
        if((++visits&8191)==0&&(expired()||out.size()>50000)){complete=false;return;}
        if((int)I.size()==S){auto Z=I;std::sort(Z.begin(),Z.end());out.insert(Z);return;}
        const bool closed=x.rank+y.rank==S+1;
        for(int u=j;u+(S-(int)I.size())<=N;++u){
          if(orig[u])continue;
          if(closed){
            if(!x.has(X[u],p)||!y.has(Y[u],p))continue;
            I.push_back(u);dfs(x,y,u+1);I.pop_back();
          }else{
            B A=x,C=y;A.in(X[u],p);C.in(Y[u],p);
            if(A.rank+C.rank>S+1)continue;
            I.push_back(u);dfs(A,C,u+1);I.pop_back();
          }
          if(!complete)break;
        }
      };
      dfs(a,b,0);
   }
   std::ofstream w(argv[2]);w<<R"({"complete":)"<<(complete?"true":"false")<<R"(,"visited_nodes":)"<<visits<<R"(,"candidate_supports":[)";
   bool k=false;for(auto&r:out){if(k)w<<",";k=true;w<<"[";for(int i=0;i<S;++i)w<<(i?",":"")<<r[i];w<<"]";}w<<"]}\n";
   std::cout<<complete<<" "<<visits<<" "<<out.size()<<"\n";
 }catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}
}
