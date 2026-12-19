#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <vector>
using namespace std;
using Row=array<double,63>;using Term=array<Row,3>;
int main(int argc,char**argv){
 int R;int n[]={7,7,9};cin>>R;vector<Term>a(R);int steps=argc>1?stoi(argv[1]):100;
 for(int k=0;k<3;++k)for(auto&r:a)for(int z=0;z<n[k]*n[(k+1)%3];++z)cin>>r[k][z];
 // All discovery steps are modest dyadic rationals and undergo independent rational replay.
 vector<int> numer={-64,-48,-32,-24,-20,-16,-12,-8,-6,-4,-3,-2,-1,1,2,3,4,6,8,12,16,20,24,32,48,64};
 for(int it=0;it<steps;++it){
  vector<array<double,3>> l(R);
  double cur=0.;for(int r=0;r<R;++r){for(int k=0;k<3;++k)for(int z=0;z<n[k]*n[(k+1)%3];++z)l[r][k]+=abs(a[r][k][z]);cur+=l[r][0]*l[r][1]*l[r][2];}
  double best=cur;array<int,4>mv{};
  for(int k=0;k<3;++k){int p=(k+2)%3,x=(k+1)%3;
   for(int i=0;i<n[k];++i)for(int j=0;j<n[k];++j)if(i!=j){
    vector<double> scores(numer.size(),cur);
    for(int r=0;r<R;++r){
     auto& row=a[r];bool active=false;
     for(int z=0;z<n[x];++z)active|=row[k][j*n[x]+z]!=0.;
     for(int z=0;z<n[p];++z)active|=row[p][z*n[k]+i]!=0.;
     if(!active)continue;
     double f0=0.,g0=0.;
     for(int z=0;z<n[x];++z)f0+=abs(row[k][i*n[x]+z]);
     for(int z=0;z<n[p];++z)g0+=abs(row[p][z*n[k]+j]);
     for(size_t h=0;h<numer.size();++h){double t=numer[h]/16.,f=l[r][k]-f0,g=l[r][p]-g0;
      for(int z=0;z<n[x];++z)f+=abs(row[k][i*n[x]+z]+t*row[k][j*n[x]+z]);
      for(int z=0;z<n[p];++z)g+=abs(row[p][z*n[k]+j]-t*row[p][z*n[k]+i]);
      scores[h]+=l[r][x]*(f*g-l[r][k]*l[r][p]);}
    }
    for(size_t h=0;h<numer.size();++h)if(scores[h]<best-1.e-7){best=scores[h];mv={k,i,j,numer[h]};}
   }
  }
  if(best>=cur-1.e-7)break;auto[k,i,j,t0]=mv;double t=t0/16.;int p=(k+2)%3,x=(k+1)%3;
  for(auto&row:a){for(int z=0;z<n[x];++z)row[k][i*n[x]+z]+=t*row[k][j*n[x]+z];for(int z=0;z<n[p];++z)row[p][z*n[k]+j]-=t*row[p][z*n[k]+i];}
  cout<<k<<" "<<i<<" "<<j<<" "<<t0<<"\n";
 }
}
