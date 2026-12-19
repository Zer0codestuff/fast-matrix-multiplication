#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
using R=std::array<int,8>;
struct V {R x;U k;int p;};
int repr(R z){int r=0,m=1,scale=0;for(int x:z)if(x){scale=x;break;}assert(scale);for(int x:z){r+=m*((x*scale)%3);m*=3;}return r;}
int main(){
 int n;std::cin>>n;assert(n<=63);std::vector<std::array<R,3>>W(n);for(auto&w:W)for(auto&r:w)for(int&i:r)std::cin>>i;
 std::vector<V>S;for(int x=1;x<6561;x++){R z{};int t=x,lead=-1;for(int i=0;i<8;i++){z[i]=t%3;t/=3;if(lead<0&&z[i])lead=z[i];}if(lead!=1)continue;
  U k=0;for(int i=0;i<n;i++){bool yes=true;for(auto&r:W[i]){int s=0;for(int j=0;j<8;j++)s+=r[j]*z[j];if(s%3)yes=false;}if(yes)k|=1ull<<i;}
  S.push_back({z,k,x});
 }
 assert(S.size()==3280);std::vector<int>hist(n+1);unsigned count=0;int best=n,ctx=0,cty=0;std::vector<std::pair<int,int>>mini;
 for(unsigned i=0;i<S.size();i++)for(unsigned j=i+1;j<S.size();j++){
  R X{},Y{};for(int a=0;a<8;a++){X[a]=(S[i].x[a]+S[j].x[a])%3;Y[a]=(S[i].x[a]+(3-S[j].x[a]))%3;}
  if(std::min(repr(X),repr(Y))<S[j].p)continue;
  int w=n-__builtin_popcountll(S[i].k&S[j].k);hist[w]++;count++;if(w<best){best=w;mini.clear();}if(w==best)mini.push_back({S[i].p,S[j].p});
 }
 assert(count==896260);std::cout<<"DONE "<<count<<" "<<best<<" "<<mini.size()<<"\n";for(int j=0;j<=n;j++)if(hist[j])std::cout<<"W "<<j<<" "<<hist[j]<<"\n";for(auto p:mini)std::cout<<"MIN "<<p.first<<" "<<p.second<<"\n";
}
