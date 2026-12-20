#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
constexpr int P=103,D=16,MAXBANK=60;
array<int,P>inv;
int id0,id1,n,tests,trials=150;
using Row=array<int,D>;
using Mat=vector<Row>;
array<array<Row,MAXBANK>,2> atoms;
struct Hit { unsigned mask; int i,j,k,l; array<int,6> f; int lrank,rrank; };
inline int red(int x){int r=x%P;return r<0?r+P:r;}
Mat null(const vector<int>&idx,int side,int&r){
 int d=side?id1:id0;Mat A;for(auto j:idx)A.push_back(atoms[side][j]);int m=A.size();r=0;
 vector<int> piv;
 for(int k=0;k<d;k++){
  int s=r;while(s<m&&!A[s][k])s++;
  if(s==m)continue;
  swap(A[r],A[s]);int z=inv[A[r][k]];
  for(int j=k;j<d;j++)A[r][j]=red(A[r][j]*z);
  for(int i=0;i<m;i++)if(i!=r&&A[i][k]){
     int a=A[i][k];for(int j=k;j<d;j++)A[i][j]=red(A[i][j]-a*A[r][j]);
  }
  piv.push_back(k);r++;
 }
 Mat Y;
 for(int j=0;j<d;j++)if(!binary_search(piv.begin(),piv.end(),j)){
  Row q{};q[j]=1;
  for(int i=0;i<r;i++)q[piv[i]]=red(-A[i][j]);
  Y.push_back(q);
 }
 return Y;
}
Mat project(const Mat&A,const Mat&B,const Mat&C){
 int r=A.size(),s=B.size();Mat Z(r),M(r);
 for(int i=0;i<r;i++)for(int j=0;j<id1;j++){
  int v=0;for(int k=0;k<id0;k++)v+=A[i][k]*C[k][j];M[i][j]=red(v);
 }
 for(int i=0;i<r;i++)for(int j=0;j<s;j++){
  int v=0;for(int k=0;k<id1;k++)v+=M[i][k]*B[j][k];Z[i][j]=red(v);
 }
 return Z;
}
bool add(array<array<int,6>,6>& B,array<int,6> f){
 for(int i=0;i<6;i++)if(f[i]){
  int c=f[i];if(!B[i][i]){
   int z=inv[c];for(int j=i;j<6;j++)B[i][j]=red(f[j]*z);
   return true;
  }
  for(int j=i;j<6;j++)f[j]=red(f[j]-c*B[i][j]);
 }
 return false;
}
int main(int argc,char**argv){
 if(argc>1)trials=atoi(argv[1]);int seconds=argc>2?atoi(argv[2]):90;
 if(!(cin>>n>>id0>>id1>>tests)||n>MAXBANK||id0>D||id1>D)return 2;
 for(int x=1;x<P;x++)for(int y=1;y<P;y++)if(x*y%P==1){inv[x]=y;break;}
 for(int j=0;j<n;j++){
  for(int i=0;i<id0;i++)cin>>atoms[0][j][i];
  for(int i=0;i<id1;i++)cin>>atoms[1][j][i];
 }
 int closed=0,done=0;auto deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
 for(int ii=0;ii<tests;ii++){
  if(chrono::steady_clock::now()>=deadline)break;
  int i0;cin>>i0;array<int,17>J;for(int i=0;i<17;i++)cin>>J[i];
  array<Mat,3>V;
  for(auto&M:V){M.resize(id0);for(int i=0;i<id0;i++)for(int j=0;j<id1;j++)cin>>M[i][j];}
  mt19937 gen(277173+317*i0);array<int,17>ind; iota(ind.begin(),ind.end(),0);
  array<array<int,6>,6>Q{};vector<Hit>obs;int sampled=0;
  for(int t=0;t<trials&&obs.size()<4;t++){
   shuffle(ind.begin(),ind.end(),gen);int k=7+gen()%6;unsigned msk=0;
   for(int j=0;j<k;j++)msk|=1u<<ind[j];
   vector<int>A,B;for(int j=0;j<17;j++)((msk>>j&1)?A:B).push_back(J[j]);
   int al,bl;Mat PA=null(A,0,al),PB=null(B,1,bl);
   if(PA.size()<2||PB.size()<2)continue;
   array<Mat,3>W;for(int p=0;p<3;p++)W[p]=project(PA,PB,V[p]);
   sampled++;
   for(int i=0;i<(int)PA.size()&&obs.size()<4;i++)for(int j=i+1;j<(int)PA.size()&&obs.size()<4;j++)
    for(int k0=0;k0<(int)PB.size()&&obs.size()<4;k0++)for(int l=k0+1;l<(int)PB.size()&&obs.size()<4;l++){
     array<int,6>F{};int a=0;
     for(int p=0;p<3;p++)for(int q=p;q<3;q++){
      int v=W[p][i][k0]*W[q][j][l]-W[p][i][l]*W[q][j][k0];
      if(p!=q)v+=W[q][i][k0]*W[p][j][l]-W[q][i][l]*W[p][j][k0];
      F[a++]=red(v);
     }
     if(add(Q,F))obs.push_back(Hit{msk,i,j,k0,l,F,al,bl});
    }
  }
  if(obs.size()==4)closed++;
  printf("C %d %d %zu\n",i0,sampled,obs.size());
  for(auto&h:obs){
   printf("W %u %d %d %d %d %d %d",h.mask,h.i,h.j,h.k,h.l,h.lrank,h.rrank);
   for(auto z:h.f)printf(" %d",z);printf("\n");
  }
  done++;
 }
 printf("TOTAL %d %d %d\n",done,tests,closed);
}
