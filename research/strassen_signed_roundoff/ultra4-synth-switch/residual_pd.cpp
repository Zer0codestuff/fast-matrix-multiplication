#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using namespace std;
using Long=__int128_t;
Long ab(Long v){return v<0?-v:v;}
// Discovery: a factor of the dyadic midpoint after subtracting delta I.
// The proof never uses floating operations other than to propose the integer factor.
int main(){int n,blocks=0;uint64_t biggest=0;
 while(cin>>n){
  if(n<=0||n>1500)throw runtime_error("n");
  vector<int64_t> A(n*n), Q(n*n);
  vector<double>L(n*n);
  for(auto &a:A){cin>>a;if(a<-(1ll<<61)||a>(1ll<<61))throw runtime_error("matrix entry");}
  if(!cin)throw runtime_error("input");
  for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
    double t=ldexp(double(A[i*n+j]),-44)-(i==j?ldexp(1.,-18):0.);
    for(int k=0;k<j;++k)t-=L[i*n+k]*L[j*n+k];
    if(i==j){if(!(t>0))throw runtime_error("non-SPD approximate factor");L[i*n+i]=sqrt(t);}
    else L[i*n+j]=t/L[j*n+j];
    double y=ldexp(L[i*n+j],30);
    if(!isfinite(y)||abs(y)>=1.e12)throw runtime_error("factor magnitude");
    Q[i*n+j]=llround(y);
  }
  vector<Long> loss(n);
  const Long delta=Long(1)<<42, step=Long(1)<<16;
  for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
    Long dot=0;for(int k=0;k<=j;++k)dot+=Long(Q[i*n+k])*Long(Q[j*n+k]);
    if(A[i*n+j]!=A[j*n+i])throw runtime_error("not symmetric");
    Long e=ab(Long(A[i*n+j])*step-(i==j?delta:0)-dot)+step;
    loss[i]+=e;if(i!=j)loss[j]+=e;
  }
  for(auto e:loss){if(e>=delta)throw runtime_error("exact residual too large");biggest=max(biggest,uint64_t(e));}
  ++blocks;
 }
 cout<<blocks<<" "<<biggest<<"\n";
}
