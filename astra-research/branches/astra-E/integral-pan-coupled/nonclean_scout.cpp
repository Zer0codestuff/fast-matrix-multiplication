#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <cmath>
using namespace std;
using U=uint64_t;
struct BP {U lo=0,hi=0;};
struct V {
 std::vector<std::vector<int>> E,P,G;
 std::vector<BP> e,p;
};
using S=array<V,3>;
int h,d,m;
bool masks(V& v){
 for(int i=0;i<d;++i) {
  BP e{},p{};
  for(int j=0;j<m;++j) {
   int x=v.E[i][j],y=v.P[i][j];
   if(abs(x)>1 || abs(y)>1)return false;
   if(x==1)e.hi|=U(1)<<j;if(x==-1)e.lo|=U(1)<<j;
   if(y==1)p.hi|=U(1)<<j;if(y==-1)p.lo|=U(1)<<j;
  }
  v.e[i]=e;v.p[i]=p;
 }
 return true;
}
bool move(S& Z,int q,int a,int b,int x) {
 auto& s=Z[q];for(int i=0;i<d;++i){s.E[i][a]+=x*s.E[i][b];s.P[i][b]-=x*s.P[i][a];}
 for(int i=0;i<m;++i)s.G[a][i]+=x*s.G[b][i];
 return masks(s);
}
BP times(BP a,int s){return s==1?a:(s==-1?BP{a.hi,a.lo}:BP{});}
int cf(BP a,int q){return int((a.hi>>q)&1)-int((a.lo>>q)&1);}
int peak(BP a,BP b,BP c) {
 if((a.hi&b.hi&c.hi)||(a.lo&b.lo&c.lo))return 3;
 if((a.hi&b.hi&~c.lo)||(a.hi&c.hi&~b.lo)||(b.hi&c.hi&~a.lo)||
    (a.lo&b.lo&~c.hi)||(a.lo&c.lo&~b.hi)||(b.lo&c.lo&~a.hi))return 2;
 return 1;
}
U supp(BP a){return a.lo|a.hi;}
int trip(const V&A,const V&B,int i,int j,int k) {
 auto a=A.e[i],b=A.e[j],c=A.e[k];
 U t=(supp(a)&supp(b))|(supp(b)&supp(c))|(supp(c)&supp(a));
 int out=1;
 while(t){int q=__builtin_ctzll(t);t&=t-1;
   out=max(out,peak(times(B.p[j],cf(a,q)),times(B.p[k],cf(b,q)),times(B.p[i],cf(c,q))));
   if(out==3)break;
 }
 return out;
}
int pairpeak(const V&A,const V&B,int i,int j,bool diag) {
 auto a=A.e[i],b=A.e[j];
 U t=supp(a)&supp(b);
 while(t){int q=__builtin_ctzll(t);t&=t-1;
  int p=cf(a,q),z=cf(b,q);
  if(diag) {
   p*= (j<=h?1:-1);z*= (i<=h?1:-1);
   if(peak(times(B.p[i],p),times(B.p[j],z),{})>1)return 2;
  }else if(peak(times(B.p[j],p),times(B.p[i],z),{})>1)return 2;
 }
 return 1;
}
pair<int,int> score(const S&Z) {
 int dt=0,rt=0;
 for(int i=0;i<d;++i)for(int j=i+1;j<d;++j)for(int k=j+1;k<d;++k){
  int a=1,b=1;for(int u=0;u<3;++u){a*=trip(Z[u],Z[(u+1)%3],i,j,k);b*=trip(Z[u],Z[(u+1)%3],i,k,j);}
  dt+=2*(a+b);
 }
 for(int i=0;i<d;++i)for(int j=i+1;j<d;++j) {
  int U[3],W[3];for(int u=0;u<3;++u){U[u]=pairpeak(Z[u],Z[(u+1)%3],i,j,false);W[u]=pairpeak(Z[u],Z[(u+1)%3],i,j,true);}
  if((i<=h)==(j<=h))rt+=4*U[0]*U[1]*U[2];
  for(int u=0;u<3;++u)rt+=2*W[u]*U[(u+1)%3]*U[(u+2)%3];
 }
 return {dt,rt};
}
int main(int argc,char**argv){
 h=atoi(argv[1]);d=2*h+1;m=2*h;assert(m<=64);
 int steps=atoi(argv[2]),seed=atoi(argv[3]);
 S Z;
 for(auto&v:Z){
  v.E=v.P=vector<vector<int>>(d,vector<int>(m));v.G=vector<vector<int>>(m,vector<int>(m));
  v.e=v.p=vector<BP>(d);
  for(int i=0;i<d;++i){for(auto&a:v.E[i])cin>>a;for(auto&a:v.P[i])cin>>a;}
  for(int i=0;i<m;++i)v.G[i][i]=1;
  assert(masks(v));
 }
 mt19937 gen(seed);auto E=score(Z);
 int best=E.first+E.second,cur=best;S B=Z;
 auto emit=[&](int i,pair<int,int> q){cout<<i<<" "<<q.first<<" "<<q.second<<" "<<q.first+q.second<<"\n";
   for(auto& z:B)for(auto& r:z.G){for(auto x:r)cout<<x<<" ";cout<<"\n";}
   cout.flush();};
 emit(0,E);
 int nn=0,valid=0;
 for(int i=1;i<=steps;++i) {
  int a=gen()%m,b=gen()%m,v=gen()%3,s=(gen()&1)?1:-1;
  if(a==b)continue;
  if(!move(Z,v,a,b,s)){assert(move(Z,v,a,b,-s));continue;}
  ++valid;
  auto q=score(Z);
  int f=q.first+q.second;
  double temp=(h/2.+2.)*(0.6+(1.-(i%1500)/1500.));
  if(f<=cur||generate_canonical<double,53>(gen)<exp((cur-f)/temp)){cur=f;++nn;}else{assert(move(Z,v,a,b,-s));}
  if(cur<best){best=cur;B=Z;emit(i,q);}
  if(i%1500==0){Z=B;cur=best;}
 }
 cout<<"valid "<<valid<<" accepted "<<nn<<"\n";
}
