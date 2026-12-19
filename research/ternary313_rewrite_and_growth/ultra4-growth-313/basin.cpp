// Rank-pair perturbations of an ordinary real/integer bilinear algorithm.
// Search may be stochastic; all published moves replay exactly over integers.
#define main first_campaign_main
#include "campaign.cpp"
#undef main
#include <cmath>
#include <numeric>
struct Opt {Move m;int delta;};
int unit(const F &v,int n){int t=0;for(int z=0;z<n;++z)t+=abs(v[z]);return t;}
int newnorm(const F&a,const F&b,int t,int l){int n=0;for(int z=0;z<l;++z){int c=a[z]+t*b[z];if(abs(c)>1)return -1;n+=abs(c);}return n;}
int main(int argc,char**argv){
 int seed=argc>1?stoi(argv[1]):37,nit=argc>2?stoi(argv[2]):1800;mt19937 rng(seed);cin>>r;Tensor T;T.a.resize(r);
 for(int k=0;k<3;++k)for(int i=0;i<r;++i)for(int j=0;j<size_[k];++j)cin>>T.a[i][k][j];
 vector<array<int,3>> l(r);
 auto refresh=[&](int i){for(int k=0;k<3;++k)l[i][k]=unit(T.a[i][k],size_[k]);};
 for(int i=0;i<r;++i)refresh(i);
 int mass=0;for(auto a:l)mass+=a[0]*a[1]*a[2];int best=mass;
 vector<Move> path,out;double temp=5;
 for(int it=0;it<nit;++it){
 auto M=T.moves();vector<Opt> O;int mind=100000;
 for(auto m:M){
 if(!m.h)continue;int i=m.i,j=m.j,k=m.k,x=(k+1)%3,p=(k+2)%3,t=m.t,sg=0;
 for(int z=0;z<size_[k];++z)if(T.a[i][k][z]){sg=T.a[i][k][z]==T.a[j][k][z]?1:-1;break;}
 int nx=newnorm(T.a[i][x],T.a[j][x],t,size_[x]),np=newnorm(T.a[j][p],T.a[i][p],-sg*t,size_[p]);
 if(nx<=0||np<=0)continue;
 int delta=l[i][k]*((nx-l[i][x])*l[i][p]+(np-l[j][p])*l[j][x]);mind=min(mind,delta);
 O.push_back({m,delta});
 }
 if(O.empty())break;
 // bounded annealing cycle; cap the exploration around the sparse basin.
 temp=1.0+12.0*(1-(it%160)/159.0)*(1-(it%160)/159.0);
 vector<double> w;double tw=0;for(auto &u:O){tw+=exp(-(u.delta-mind)/temp);w.push_back(tw);}
 int at=lower_bound(w.begin(),w.end(),generate_canonical<double,32>(rng)*tw)-w.begin();if(at>=(int)O.size())at=O.size()-1;
 auto m=O[at].m;T.apply(m,true);refresh(m.i);refresh(m.j);mass+=O[at].delta;path.push_back(m);
 if(mass<best){best=mass;out=path;}
 }
 cout<<best<<"\n";for(auto m:out)cout<<m.h<<" "<<m.k<<" "<<m.i<<" "<<m.j<<" "<<m.t<<"\n";
}
