#include <algorithm>
#include <cmath>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using namespace std;
using Row=vector<double>;using M=vector<Row>;
bool chol(const M& a,M &l){int n=a.size();l=M(n,Row(n));
 for(int i=0;i<n;++i)for(int j=0;j<=i;++j){double v=a[i][j];for(int k=0;k<j;++k)v-=l[i][k]*l[j][k];
 if(i==j){if(v<=0.)return false;l[i][i]=sqrt(v);}else l[i][j]=v/l[j][j];}
 return true;
}
Row solve(const M&l,Row b){int n=b.size();for(int i=0;i<n;++i){for(int j=0;j<i;++j)b[i]-=l[i][j]*b[j];b[i]/=l[i][i];}
 for(int i=n-1;i>=0;--i){for(int j=i+1;j<n;++j)b[i]-=l[j][i]*b[j];b[i]/=l[i][i];}return b;}
double val(const M&g,const Row&d,double mu,M&l){int n=d.size();M a=g;double s=0;for(int i=0;i<n;++i){a[i][i]+=d[i];s+=d[i];}
 if(!chol(a,l))return numeric_limits<double>::infinity();
 for(int i=0;i<n;++i)s-=2*mu*log(l[i][i]);return s;}
int main(){int n;while(cin>>n){if(n==0)break;M g(n,Row(n)),l;Row d(n,0.);
 for(int i=0;i<n;++i){for(int j=0;j<n;++j){double x;cin>>x;g[i][j]=-x;d[i]+=abs(x);}d[i]+=1.;}
 for(int st=0;st<11;++st){double mu=pow(.245,st)*10;
 for(int it=0;it<25;++it){double v=val(g,d,mu,l);M K(n),h(n,Row(n)),ll;Row r(n);
 for(int i=0;i<n;++i){Row one(n);one[i]=1;K[i]=solve(l,one);}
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
