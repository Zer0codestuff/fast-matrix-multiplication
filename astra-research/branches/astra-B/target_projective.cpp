#include <cassert>
#include <iostream>
#include <algorithm>
#include <vector>
#include <numeric>
#include <limits>
#include <unordered_map>
using namespace std;
using I=long long;using J=__int128_t;
using Row=vector<pair<int,I>>;
struct C{int score;int a,b;};
int weight=3,threshold=3,numc=4;
int wt(const Row&R){return (R.size()-1)*weight+count_if(R.begin(),R.end(),[](auto p){return abs(p.second)!=1;});}
C cut(const Row&A,const Row&B){
 // Premerge supports, and histogram the exact small coefficients a/b in A - (a/b)*B.
 vector<pair<I,I>> both;vector<pair<int,int>> rat;int oa=0,ob=0;int smA=0,smB=0;
 int i=0,j=0;
 while(i<A.size()||j<B.size()){
    if(j==B.size()||(i<A.size()&&A[i].first<B[j].first)){oa++;smA+=abs(A[i++].second)!=1;}
    else if(i==A.size()||B[j].first<A[i].first){ob++;smB+=abs(B[j++].second)!=1;}
    else{
      I a=A[i++].second,b=B[j++].second;both.emplace_back(a,b);
      I s=gcd(a,b);if(b<0)s=-s;
      if(abs(a/s)<=128&&b/s<=128&&abs(a/s)+b/s>2)rat.emplace_back(a/s,b/s);
    }
 }
 auto cost=[&](int a,int b){
  int cnt=oa+ob,sc=(b==1?smA:oa)+(abs(a)==1?smB:ob);
  for(auto [x,y]:both){J d=J(b)*x-J(a)*y;if(d){cnt++;sc+=(d!=1&&d!=-1);}}
  return weight*cnt + sc + (a!=b&&a!=-b)+(b!=1);
 };
 C best{cost(1,1),1,1};int neg=cost(-1,1);if(neg<best.score)best={neg,-1,1};
 if(rat.size()<threshold)return best;
 sort(rat.begin(),rat.end());vector<pair<int,pair<int,int>>>freq;
 for(int l=0,h;l<rat.size();l=h){for(h=l+1;h<rat.size()&&rat[l]==rat[h];h++);if(h-l>=threshold)freq.push_back({h-l,rat[l]});}
 int m=min(numc,int(freq.size()));partial_sort(freq.begin(),freq.begin()+m,freq.end(),greater<>());
 for(int k=0;k<m;k++){
   auto [a,b]=freq[k].second;int e=cost(a,b);
   if(e<best.score)best={e,a,b};
 }
 return best;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 if(argc>1)weight=atoi(argv[1]);if(argc>2)threshold=atoi(argv[2]);if(argc>3)numc=atoi(argv[3]);assert(weight>0&&threshold>0&&numc>=0);
 int n;cin>>n;vector<Row> W(n);
 for(auto& row:W){int s;cin>>s;row.resize(s);for(auto&[i,c]:row)cin>>i>>c;}
 vector<C>S(n);vector<int>P(n,-1);vector<bool>seen(n);
 for(int i=0;i<n;i++)S[i]={wt(W[i]),0,1};
 for(int z=0;z<n;z++){
    int i=-1;for(int j=0;j<n;j++)if(!seen[j]&&(i<0||S[j].score<S[i].score))i=j;
    assert(i>=0);seen[i]=true;cout<<i<<' '<<P[i]<<' '<<S[i].a<<' '<<S[i].b<<' '<<S[i].score<<'\n';
    for(int j=0;j<n;j++)if(!seen[j]){C t=cut(W[j],W[i]);if(t.score<S[j].score){S[j]=t;P[j]=i;}}
 }
}
