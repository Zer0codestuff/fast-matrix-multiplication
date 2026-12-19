#include <cstdio>
#include <vector>
#include <queue>
#include <array>
#include <algorithm>
#include <map>
#include <fstream>
#include <cstdlib>
using P=std::pair<int,int>;
int main(int argc,char**argv){
 if(argc!=4)return 1;
 std::ifstream in(argv[1]);int stage=std::atoi(argv[3]),n,m;std::array<int,3>d;
 in>>n>>m>>d[0]>>d[1]>>d[2];if(!in)return 2;
 int U=d[0]*d[1]*d[2];
 std::vector<std::vector<P>> rows(U),cols;
 auto col=[&](std::array<int,3>&z,int coef){
  int row=(z[0]*d[1]+z[1])*d[2]+z[2],j=int(cols.size())-1; if(!coef||row<0||row>=U||j<0)std::abort();
  rows[row].emplace_back(j,coef);cols[j].emplace_back(row,coef);
 };
 for(int j=0;j<n+m;j++){
  std::array<std::vector<P>,3> atom;
  for(int k=0;k<3;k++){
   int l;in>>l;atom[k].resize(l);for(auto& q:atom[k])in>>q.first>>q.second;
  }
  if(j>=n&&stage<1)continue;
  for(int k=0;k<3;k++){
   int l=(k+1)%3,m=(k+2)%3;
   for(int q=0;q<d[k];q++){
    if(k<2&&atom[k][0].first==q)continue;
    cols.emplace_back();std::array<int,3>z;z[k]=q;
    for(auto X:atom[l])for(auto Y:atom[m]){z[l]=X.first;z[m]=Y.first;col(z,X.second*Y.second);}
   }
  }
 }
 int na;in>>na;
 for(int k=0;k<na;k++){
  int axis,m;in>>axis>>m;std::vector<std::array<int,3>>V(m);
  for(auto&t:V)for(int&a:t)in>>a;
  if(stage<2)continue;
  for(int i=0;i<d[axis];i++){
   cols.emplace_back();
   for(auto t:V){
    std::array<int,3>z;z[axis]=i;z[(axis+1)%3]=t[0];z[(axis+2)%3]=t[1];col(z,t[2]);
   }
  }
 }
 cols.emplace_back();int rhs=cols.size()-1,nr;in>>nr;
 for(int i=0;i<nr;i++){std::array<int,3>z;int coef;for(int&a:z)in>>a;in>>coef;col(z,coef);}
 assert_like:
 if(!in)return 3;
 std::vector<int>s(U),order(cols.size(),0),witness(cols.size(),-1);
 std::queue<int> Q;
 long edges=0;for(int i=0;i<U;i++){s[i]=rows[i].size();edges+=s[i];if(s[i]==1)Q.push(i);}
 std::printf("rows %d cols %zu edges %ld\n",U,cols.size(),edges);std::fflush(stdout);
 int peeled=0;
 while(!Q.empty()){
  int i=Q.front();Q.pop();if(s[i]!=1)continue;
  int j=-1;for(auto q:rows[i])if(!order[q.first]){j=q.first;break;}
  if(j<0)return 4;
  order[j]=++peeled;witness[j]=i;
  for(auto q:cols[j])if(--s[q.first]==1)Q.push(q.first);
  if(j==rhs)break;
 }
 printf("RHS %s order %d peeled %d total %zu\n",order[rhs]?"peeled":"retained",order[rhs],peeled,cols.size());
 std::ofstream out(argv[2]);out<<rhs<<" "<<order[rhs]<<" "<<peeled<<"\n";
 if(!order[rhs])return 0;
 std::vector<int> seen(cols.size(),0);std::queue<int> S;S.push(rhs);seen[rhs]=1;
 while(!S.empty()){
  int j=S.front();S.pop();int r=witness[j];if(r<0)return 5;
  out<<j<<" "<<order[j]<<" "<<r<<" "<<rows[r].size();
  for(auto q:rows[r]){
   out<<" "<<q.first<<" "<<q.second;
   if(q.first==j)continue;
   if(order[q.first]==0||order[q.first]>=order[j])return 6;
   if(!seen[q.first]){seen[q.first]=1;S.push(q.first);}
  }
  out<<"\n";
 }
}
