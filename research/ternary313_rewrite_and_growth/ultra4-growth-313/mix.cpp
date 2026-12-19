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
 int R,seed=argc>1?stoi(argv[1]):23,max_sweeps=argc>2?stoi(argv[2]):20;mt19937 rng(seed);
 cin>>R;Row e{};for(int &v:e)cin>>v;
 vector<Edges>A(R);Row outer{};for(int r=0;r<R;++r)for(int z=0;z<63;++z){int c;cin>>c;if(c)A[r].push_back({z,c});outer[z]+=c;}
 vector<Row>rot(63),G(63);
 for(int j=0;j<63;++j)for(int q=0;q<63;++q)rot[j][q]=e[((q/7+j/7)%9)*7+(q%7+j%7)%7];
 vector<int> perm(R);iota(perm.begin(),perm.end(),0);
 vector<int> sh(R); for(int r=0;r<R;++r){sh[r]=rng()%63;for(auto [z,c]:A[r])for(int j=0;j<63;++j)G[z][j]+=c*rot[sh[r]][j];}
 int lower=(*max_element(outer.begin(),outer.end())*accumulate(e.begin(),e.end(),0)+62)/63;
 auto mx=[&](){int m=0;for(auto&z:G)m=max(m,*max_element(z.begin(),z.end()));return m;};
 int best=mx();auto record=sh; int cutoff=lower+(best-lower)*3/4;
 for(int sweep=0;sweep<max_sweeps;++sweep){
  bool changed=false;shuffle(perm.begin(),perm.end(),rng);
  for(int r:perm){
   int old=sh[r],take=old;int64_t bcost=INT64_MAX;
   for(auto [z,c]:A[r])for(int j=0;j<63;++j)G[z][j]-=c*rot[old][j];
   for(int f=0;f<63;++f){int s=(f+old)%63;int64_t cost=0;
    for(auto [z,c]:A[r])for(int j=0;j<63;++j){int64_t over=G[z][j]+c*rot[s][j]-cutoff;if(over>0)cost+=over*over;}
    if(cost<bcost){take=s;bcost=cost;if(!cost)break;}
   }
   for(auto [z,c]:A[r])for(int j=0;j<63;++j)G[z][j]+=c*rot[take][j];
   sh[r]=take;changed|=take!=old;
   int score=mx();if(score<best){best=score;record=sh;}
  }
  if(!changed||mx()<=cutoff||sweep%3==2)cutoff=lower+(best-lower)*(sweep%3==2?1:2)/3;
 }
 cout<<best<<" "<<lower<<"\n";for(int s:record)cout<<s<<" ";cout<<"\n";
}
