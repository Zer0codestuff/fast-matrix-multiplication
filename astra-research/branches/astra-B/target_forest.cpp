#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <limits>
using namespace std;
using i64=long long;
using Row=vector<pair<int,i64>>;
struct Edge{int score;int sign;};
int weight=1;
int unit(i64 a){return a==0?0:weight+(abs(a)!=1);}
int wt(const Row&X){int r=-weight;for(auto [i,c]:X)r+=unit(c);return r;}
Edge cost(const Row&A,const Row&B){
    int plus=0,minus=0;
    int a=0,b=0;
    while(a<int(A.size())||b<int(B.size())){
      if(b==int(B.size())||(a<int(A.size())&&A[a].first<B[b].first)){
         plus+=unit(A[a].second);minus+=unit(A[a].second);a++;
      }else if(a==int(A.size())||B[b].first<A[a].first){
         plus+=unit(B[b].second);minus+=unit(B[b].second);b++;
      }else{
         i64 x=A[a].second,y=B[b].second;
         plus+=unit(x+y);minus+=unit(x-y);a++;b++;
      }
    }
    // A minus parent is reconstructed with A = delta + parent.
    return minus<=plus?Edge{minus,1}:Edge{plus,-1};
}
int main(int argc,char** argv){
    if(argc>1)weight=atoi(argv[1]);assert(weight>=1);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int m;cin>>m;
    vector<Row>C(m);
    for(auto &X:C){
       int d;cin>>d;
       assert(d>0);X.resize(d);
       for(auto &[i,c]:X){cin>>i>>c;assert(c);}
       assert(is_sorted(X.begin(),X.end()));
    }
    vector<int> score(m),parent(m,-1),sgn(m,0);vector<bool>used(m);
    for(int j=0;j<m;j++)score[j]=wt(C[j]);
    int total=0;
    for(int t=0;t<m;t++){
       int i=-1;
       for(int x=0;x<m;x++)if(!used[x]&&(i<0||score[x]<score[i]))i=x;
       assert(i>=0);used[i]=true;total+=score[i];
       cout<<i<<" "<<parent[i]<<" "<<sgn[i]<<" "<<score[i]<<"\n";
       for(int y=0;y<m;y++)if(!used[y]){
           Edge edge=cost(C[y],C[i]);
           if(edge.score<score[y]){score[y]=edge.score;parent[y]=i;sgn[y]=edge.sign;}
       }
    }
    cout<<"TOTAL "<<total<<"\n";
}
