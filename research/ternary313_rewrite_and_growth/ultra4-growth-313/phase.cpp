#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Row=array<int,63>;
using Edges=vector<pair<int,int>>;
int main(int argc,char**argv){
 int R,seed=argc>1?stoi(argv[1]):23,niter=argc>2?stoi(argv[2]):60000;mt19937 rng(seed);cin>>R;
 vector<array<Edges,63>>v(R);vector<int>ord(R),s(R),bestS(R);iota(ord.begin(),ord.end(),0);
 int total=0,maxv=0;Row G{};
 for(int r=0;r<R;++r)for(int z=0;z<63;++z){int c;cin>>c;total+=c;maxv=max(c,maxv);if(!c)continue;
 for(int h=0;h<63;++h)v[r][h].push_back({((z/7+h/7)%9)*7+(z%7+h%7)%7,c});}
 shuffle(ord.begin(),ord.end(),rng);
 auto update=[&](int r,int h,int sign){for(auto [z,c]:v[r][h])G[z]+=sign*c;};
 auto assign=[&](int r){int h0=rng()%63,best=h0;int64_t bs=INT64_MAX;for(int u=0;u<63;++u){int h=(h0+u)%63;int64_t score=0;for(auto [z,c]:v[r][h])score+=int64_t(c)*G[z];if(score<bs){bs=score;best=h;}}s[r]=best;update(r,best,1);};
 for(int r:ord)assign(r);
 int bmax=INT32_MAX;int64_t bvar=INT64_MAX;
 auto record=[&](){int m=*max_element(G.begin(),G.end());int64_t cost=0;for(int q:G)cost+=int64_t(q)*q;if(m<bmax||(m==bmax&&cost<bvar)){bmax=m;bvar=cost;bestS=s;}};
 record();
 for(int it=0;it<niter&&bmax>(total+62)/63;++it){
 int r=rng()%R;update(r,s[r],-1);assign(r);record();
 if(it%1500==1499){s=bestS;G.fill(0);for(int j=0;j<R;++j)update(j,s[j],1);
 for(int j=0;j<14;++j){int k=rng()%R;update(k,s[k],-1);s[k]=rng()%63;update(k,s[k],1);}}
 }
 cout<<bmax<<" "<<total<<" "<<maxv<<"\n";for(int c:bestS)cout<<c<<" ";cout<<"\n";
}
