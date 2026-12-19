#include <algorithm>
#include <cmath>
#include <iostream>
#include <limits>
#include <vector>
#include <iomanip>
using namespace std;
using Row=vector<double>;using M=vector<Row>;using S=vector<pair<int,int>>;
bool chol(const M& a,M &l){int n=a.size();l=M(n,Row(n));
 for(int i=0;i<n;++i)for(int j=0;j<=i;++j){double v=a[i][j];for(int k=0;k<j;++k)v-=l[i][k]*l[j][k];
 if(i==j){if(v<=0.)return false;l[i][i]=sqrt(v);}else l[i][j]=v/l[j][j];}return true;}
Row solve(const M&l,Row b){int n=b.size();for(int i=0;i<n;++i){for(int j=0;j<i;++j)b[i]-=l[i][j]*b[j];b[i]/=l[i][i];}
 for(int i=n-1;i>=0;--i){for(int j=i+1;j<n;++j)b[i]-=l[j][i]*b[j];b[i]/=l[i][i];}return b;}
double val(const M&g,const Row&d,double mu,M&l){int n=d.size();M a=g;double s=0;for(int i=0;i<n;++i){a[i][i]+=d[i];s+=d[i];}
 if(!chol(a,l))return numeric_limits<double>::infinity();
 for(int i=0;i<n;++i)s-=2*mu*log(l[i][i]);return s;}
M inv(const M& l){int n=l.size();M K(n);for(int i=0;i<n;++i){Row one(n);one[i]=1;K[i]=solve(l,one);}return K;}
pair<Row,Row> fit(const vector<S>& Z,const Row &w,int n,const Row &d0,const M &Gprev,bool warm,double mu0){
 M g(n,Row(n));for(int a=0;a<(int)Z.size();++a)for(auto[i,u]:Z[a])for(auto[j,v]:Z[a])g[i][j]-=w[a]*u*v;
 Row d(n,0.); M l;
 for(int i=0;i<n;++i){for(int j=0;j<n;++j)d[i]+=abs(g[i][j]);d[i]+=1.;}
 if(warm&&int(d0.size())==n)d=d0;
 double v=val(g,d,mu0,l);if(!isfinite(v))for(int i=0;i<n;++i){for(int j=0;j<n;++j)d[i]+=abs(g[i][j]-Gprev[i][j]);}
 vector<double> mus=warm?vector<double>{mu0}:vector<double>{.5,.1,mu0};
 for(double mu:mus)for(int it=0;it<10;++it){
   v=val(g,d,mu,l);if(!isfinite(v))throw runtime_error("initial");
   M K=inv(l),h(n,Row(n)),ll;Row r(n);
   for(int i=0;i<n;++i){r[i]=1-mu*K[i][i];for(int j=0;j<n;++j)h[i][j]=mu*K[i][j]*K[i][j];}
   if(!chol(h,ll))break;Row dx=solve(ll,r);double step=1.,s=0.;for(int i=0;i<n;++i)s+=r[i]*dx[i];
   if(s<1.e-13)break;Row u(n);bool ok=false;
   while(step>1.e-10){for(int i=0;i<n;++i)u[i]=d[i]-step*dx[i];
     if(val(g,u,mu,ll)<v-0.01*step*s){d=u;ok=true;break;}step*=.5;}
   if(!ok||s<1.e-10)break;
 }
 val(g,d,mu0,l);M K=inv(l);Row derivative(Z.size()), packed;
 for(int a=0;a<(int)Z.size();++a)for(auto[i,u]:Z[a])for(auto[j,v]:Z[a])derivative[a]+=mu0*w[a]*u*v*K[i][j];
 packed.reserve(n*n);for(const auto&a:g)for(auto x:a)packed.push_back(x);
 d.insert(d.end(),packed.begin(),packed.end());
 return {d,derivative};
}
M previous(const Row &d,int n){M Q(n,Row(n));if(d.empty())return Q;for(int i=0;i<n;++i)for(int j=0;j<n;++j)Q[i][j]=d[n+i*n+j];return Q;}
int main(int argc,char**argv){
 int n,m,r,nit=argc>1?stoi(argv[1]):40;while(cin>>n>>m>>r){
 vector<S>U(r),V(r);for(auto A:{&U,&V})for(auto &z:*A){int a;cin>>a;for(int i=0;i<a;++i){int j,k;cin>>j>>k;z.push_back({j,k});}}
 Row x(r,0.),bestx=x,left,right;double best=numeric_limits<double>::infinity();
 double mu=0.015;
 for(int it=0;it<nit;++it){
   Row wu(r),wv(r);for(int j=0;j<r;++j){wu[j]=exp(x[j])*V[j].size()/U[j].size();wv[j]=1/wu[j];}
   bool warm=it>0;
   auto f=fit(U,wu,n,warm?Row(left.begin(),left.begin()+n):Row{},previous(left,n),warm,mu);
   auto g=fit(V,wv,m,warm?Row(right.begin(),right.begin()+m):Row{},previous(right,m),warm,mu);
   double a=0,b=0;for(int i=0;i<n;++i)a+=f.first[i];for(int i=0;i<m;++i)b+=g.first[i];
   left=move(f.first);right=move(g.first);
   if(a*b<best){best=a*b;bestx=x;}
   const double step=8./(1.+it*.08);
   for(int j=0;j<r;++j)x[j]=clamp(x[j]-step*(f.second[j]/a-g.second[j]/b),-1.6,1.6);
 }
 for(double v:bestx)cout<<llround(exp(v)*100000.)<<" ";cout<<"\n";
 }}
