#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
constexpr int MAX=16;
int h,d,m,cap;
struct V{vector<int> v;uint64_t edges;};
vector<V>S;vector<int> pick;
I cases=0, invertible=0;
long long normalize(long long a,long long b){return std::gcd(abs(a),abs(b));}
bool check(){
 ++cases;
 I A[MAX][MAX]={},P[MAX][MAX]={};
 for(int i=0;i<m;++i){
  for(int j=0;j<m;++j)A[i][j]=S[pick[j]].v[i]; // delete final negative label
  for(int j=0;j<d;++j)P[i][j]=(i==j?(i<=h?1:-1):0)-1; // E P = W - 11^T
 }
 // Fraction-free Bareiss Gauss-Jordan on [A|P], yielding det*I.
 I prev=1;
 for(int k=0;k<m;++k){
  int i=k;while(i<m&&!A[i][k])++i;if(i==m)return false;
  if(i!=k){for(int j=0;j<m;++j)swap(A[k][j],A[i][j]);for(int j=0;j<d;++j)swap(P[k][j],P[i][j]);}
  I t=A[k][k];
  for(int i=0;i<m;++i)if(i!=k){
   I s=A[i][k];
   for(int j=0;j<m;++j)if(j!=k){I v=t*A[i][j]-s*A[k][j];assert(v%prev==0);A[i][j]=v/prev;}
   for(int j=0;j<d;++j){I v=t*P[i][j]-s*P[k][j];assert(v%prev==0);P[i][j]=v/prev;}
   A[i][k]=0;
  }
  prev=t;
 }
 if(abs(prev)!=1)return false;
 ++invertible;
 for(int i=0;i<m;++i)for(int j=0;j<d;++j)if(abs(P[i][j])>1)return false;
 for(int k:pick){for(int x:S[k].v)cout<<x<<" ";cout<<"\n";}
 cout<<"dyadic dual:\n";
 for(int i=0;i<m;++i){for(int j=0;j<d;++j)cout<<P[i][j]/prev<<" ";cout<<"\n";}
 return true;
}
bool dfs(int a,uint64_t mask){
 if(int(pick.size())==m)return check();
 for(int i=a;i+int(m-pick.size())<=int(S.size());++i){
  uint64_t q=mask|S[i].edges;
  if(__builtin_popcountll(q)>cap)continue;
  pick.push_back(i);if(dfs(i+1,q))return true;pick.pop_back();
 }
 return false;
}
int main(int argc,char**argv){
 h=atoi(argv[1]);cap=atoi(argv[2]);d=2*h+1;m=d-1;
 vector<int> v(d);
 function<void(int)> rec=[&](int i){
   if(i<d){for(int j=-1;j<2;++j){v[i]=j;rec(i+1);}return;}
   int z=0,j=0;while(j<d&&v[j]==0)++j;if(j==d||v[j]!=1)return;
   for(int j=0;j<d;++j)z+=(j<=h?1:-1)*v[j];if(z)return;
   uint64_t s=0;
   for(int j=0;j<d;++j)for(int k=j+1;k<d;++k)if(v[j]*v[k]>0){
     if((j<=h)==(k<=h))return;
     s|=uint64_t(1)<<(j*h+(k-h-1));
   }
   if(__builtin_popcountll(s)<=cap)S.push_back({v,s});
 };
 rec(0);
 bool ok=dfs(0,0);
 cout<<"h "<<h<<" vectors "<<S.size()<<" cap "<<cap<<" complete_bases_tested "<<cases<<" det_unit "<<invertible<<" found "<<ok<<"\n";
}
