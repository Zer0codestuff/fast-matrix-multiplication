#include <algorithm>
#include <cmath>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using namespace std;
using Row=vector<double>;using M=vector<Row>;
extern "C" void dpotrf_(const char*,const int*,double*,const int*,int*);
extern "C" void dpotri_(const char*,const int*,double*,const int*,int*);
bool chol(const M& a,M &l){int n=a.size();char lower='L';int info=0;Row x(n*n);
 for(int j=0;j<n;++j)for(int i=j;i<n;++i)x[j*n+i]=a[i][j];
 dpotrf_(&lower,&n,x.data(),&n,&info);if(info)return false;
 l=M(n,Row(n));for(int j=0;j<n;++j)for(int i=j;i<n;++i)l[i][j]=x[j*n+i];
 return true;
}
M inverse(const M& l){int n=l.size();char lower='L';int info=0;Row x(n*n);
 for(int j=0;j<n;++j)for(int i=j;i<n;++i)x[j*n+i]=l[i][j];
 dpotri_(&lower,&n,x.data(),&n,&info);if(info)throw runtime_error("numerical inverse");
 M ans(n,Row(n));for(int j=0;j<n;++j)for(int i=j;i<n;++i)ans[i][j]=ans[j][i]=x[j*n+i];
 return ans;
}
Row solve(const M&l,Row b){int n=b.size();for(int i=0;i<n;++i){for(int j=0;j<i;++j)b[i]-=l[i][j]*b[j];b[i]/=l[i][i];}
 for(int i=n-1;i>=0;--i){for(int j=i+1;j<n;++j)b[i]-=l[j][i]*b[j];b[i]/=l[i][i];}return b;}
double val(const M&g,const Row&d,double mu,M&l){int n=d.size();M a=g;double s=0;for(int i=0;i<n;++i){a[i][i]+=d[i];s+=d[i];}
 if(!chol(a,l))return numeric_limits<double>::infinity();
 for(int i=0;i<n;++i)s-=2*mu*log(l[i][i]);return s;}
int main(){int n;while(cin>>n){if(n==0)break;M g(n,Row(n)),l;Row d(n,0.);
 for(int i=0;i<n;++i){for(int j=0;j<n;++j){double x;cin>>x;g[i][j]=-x;d[i]+=abs(x);}d[i]+=1.;}
 for(int st=0;st<11;++st){double mu=pow(.245,st)*10;
 for(int it=0;it<25;++it){double v=val(g,d,mu,l);M K=inverse(l),h(n,Row(n)),ll;Row r(n);
 for(int i=0;i<n;++i){r[i]=1-mu*K[i][i];for(int j=0;j<n;++j)h[i][j]=mu*K[i][j]*K[i][j];}
 if(!chol(h,ll))break;Row dx=solve(ll,r);double step=1.,s=0.;for(int i=0;i<n;++i)s+=r[i]*dx[i];
 if(s<1.e-16)break;Row u(n);bool ok=false;
 while(step>1.e-10){for(int i=0;i<n;++i)u[i]=d[i]-step*dx[i];
 if(val(g,u,mu,ll)<v-0.01*step*s){d=u;ok=true;break;}step*=.5;}
 if(!ok||s<1.e-12)break;
 }}
 // Output outward on a fixed integer grid. The separate integer replay rejects any bad factor.
 for(double v:d)cout<<static_cast<long long>(ceil(v*100000))+2<<" ";
 cout<<"\n";
}}
