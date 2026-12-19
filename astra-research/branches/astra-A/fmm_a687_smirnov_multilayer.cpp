#include <cstdio>
#include <vector>
#include <deque>
#include <array>
#include <algorithm>
#include <map>
#include <fstream>
#include <cstdlib>
#include <tuple>
using P=std::pair<int,int>;
int main(int argc,char**argv){
 if(argc!=5)return 1;
 std::ifstream in(argv[1]),la(argv[2]);int mode=std::atoi(argv[4]),n,m;std::array<int,3>d;
 in>>n>>m>>d[0]>>d[1]>>d[2];if(!in||!la)return 2;
 int U=d[0]*d[1]*d[2],N=U*5;
 std::vector<std::vector<P>> rows(N),cols;
 auto col=[&](std::array<int,3>&z,int e,int coef){
  int row=(e+3)*U+(z[0]*d[1]+z[1])*d[2]+z[2],j=int(cols.size())-1; if(!coef||row<0||row>=N||j<0)std::abort();
  rows[row].emplace_back(j,coef);cols[j].emplace_back(row,coef);
 };
 for(int j=0;j<n+m;j++){
  std::array<std::vector<P>,3> atom;
  for(int k=0;k<3;k++){
   int l;in>>l;atom[k].resize(l);for(auto& q:atom[k])in>>q.first>>q.second;
  }
  if(j>=n)continue;
  for(int k=0;k<3;k++){
   int l=(k+1)%3,m=(k+2)%3;
   for(int q=0;q<d[k];q++){
    if(k<2&&atom[k][0].first==q)continue;
    cols.emplace_back();std::array<int,3>z;z[k]=q;
    for(auto X:atom[l])for(auto Y:atom[m]){z[l]=X.first;z[m]=Y.first;col(z,1,X.second*Y.second);}
   }
  }
 }
 int na;in>>na;
 for(int k=0;k<na;k++){
  int axis,m;in>>axis>>m;std::vector<std::array<int,3>>V(m);
  for(auto&t:V)for(int&a:t)in>>a;
  for(int i=0;i<d[axis];i++){
   cols.emplace_back();
   for(auto t:V){
    std::array<int,3>z;z[axis]=i;z[(axis+1)%3]=t[0];z[(axis+2)%3]=t[1];col(z,1,t[2]);
   }
  }
 }
 for(int j=0;j<m;j++){
  std::array<std::vector<std::tuple<int,int,int>>,3>A;
  std::array<int,3>v;
  for(int k=0;k<3;k++){
   int ell;la>>ell;if(!la||!ell)return 7;A[k].resize(ell);
   for(auto&[e,i,x]:A[k])la>>e>>i>>x;
   v[k]=std::get<0>(A[k][0]);
  }
  int m0=v[0]+v[1]+v[2];
  for(int k=0;k<3;k++){
   // mode=-1 all strictly positive individual shifts, linearized in auxiliary deformation.
   // mode=0,1,2 full low shifts for one mode only, high shifts elsewhere. Truly linear through degree one.
   // mode=3 allow shifts 0 in all modes: purely linearized.
   int lower=mode==3?0:((mode<0||mode==k)?1:1-m0);
   int l=(k+1)%3,r=(k+2)%3;
   for(int de=lower;de<=1-m0;de++){
    std::map<std::tuple<int,int,int>,int>C;
    for(auto [e,i,x]:A[l])for(auto [f,j,y]:A[r])
     if(v[k]+de+e+f<=1)C[{v[k]+de+e+f,i,j}]+=x*y;
    for(int q=0;q<d[k];q++){
     cols.emplace_back();std::array<int,3>z;z[k]=q;
     for(auto [p,w]:C)if(w){
      auto[e,i,j]=p;z[l]=i;z[r]=j;col(z,e,w);
     }
    }
   }
  }
 }
 cols.emplace_back();int rhs=cols.size()-1,nr;in>>nr;
 for(int i=0;i<nr;i++){std::array<int,3>z;int coef;for(int&a:z)in>>a;in>>coef;col(z,1,coef);}
 if(!in||!la)return 3;
 std::vector<int>s(N),order(cols.size(),0),witness(cols.size(),-1);
 std::deque<int> Q;
 long edges=0;for(int i=0;i<N;i++){s[i]=rows[i].size();edges+=s[i];if(s[i]==1)Q.push_back(i);}
 std::printf("rows %d cols %zu edges %ld\n",N,cols.size(),edges);std::fflush(stdout);
 int peeled=0;
 while(!Q.empty()){
  int i=Q.front();Q.pop_front();if(s[i]!=1)continue;
  int j=-1;for(auto q:rows[i])if(!order[q.first]){j=q.first;break;}
  if(j<0)return 4;
  order[j]=++peeled;witness[j]=i;
  for(auto q:cols[j])if(--s[q.first]==1)Q.push_back(q.first);
  if(j==rhs)break;
 }
 printf("RHS %s order %d peeled %d total %zu\n",order[rhs]?"peeled":"retained",order[rhs],peeled,cols.size());
 std::ofstream out(argv[3]);out<<rhs<<" "<<order[rhs]<<" "<<peeled<<"\n";
 if(!order[rhs])return 0;
 std::vector<int> seen(cols.size(),0);std::deque<int> S;S.push_back(rhs);seen[rhs]=1;
 while(!S.empty()){
  int j=S.front();S.pop_front();int r=witness[j];if(r<0)return 5;
  out<<j<<" "<<order[j]<<" "<<r<<" "<<rows[r].size();
  for(auto q:rows[r]){
   out<<" "<<q.first<<" "<<q.second;
   if(q.first==j)continue;
   if(order[q.first]==0||order[q.first]>=order[j])return 6;
   if(!seen[q.first]){seen[q.first]=1;S.push_back(q.first);}
  }
  out<<"\n";
 }
}
