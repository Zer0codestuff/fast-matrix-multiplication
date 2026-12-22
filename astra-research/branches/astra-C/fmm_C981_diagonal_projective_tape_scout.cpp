#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P= array<int,4>; using M=uint64_t;
struct Row {M mask; array<int8_t,40> z;};
vector<P> rays(int k) {
 vector<P> a;
 for(int i=-k;i<=k;i++)for(int j=-k;j<=k;j++)for(int l=-k;l<=k;l++)for(int m=-k;m<=k;m++){
  P p{i,j,l,m};
  int g=0, f=0; for(int x:p) {g=gcd(g,abs(x));if(!f&&x)f=x;}
  if(g==1&&f>0)a.push_back(p);
 }
 return a;
}
int dot(P p,P q) {int s=0;for(int i=0;i<4;i++)s+=p[i]*q[i];return s;}
int pc(M m){return __builtin_popcountll(m);}
int power(int x,int a){int r=1;for(;a;a>>=1,x=x*x%101)if(a&1)r=r*x%101;return r;}
int mat_rank(const vector<P>& pts,M s,const vector<Row>& rows, const vector<int>& valid) {
 int r=0, k=0;
 int B[40][40]{}; int idx[40]{};
 for(int i=0;i<40;i++)if(s>>i&1)idx[k++]=i;
 auto ins=[&](auto v){
  int a[40]; for(int i=0;i<k;i++){a[i]=v(idx[i])%101;if(a[i]<0)a[i]+=101;}
  for(int j=0;j<k;j++)if(a[j]){
   if(!B[j][j]){
    int h=power(a[j],99);for(int l=j;l<k;l++)B[j][l]=a[l]*h%101;
    ++r;return;
   }
   int h=a[j];a[j]=0;for(int l=j+1;l<k;l++){a[l]-=h*B[j][l]%101;if(a[l]<0)a[l]+=101;}
  }
 };
 for(int z=0;z<4;z++)ins([&](int i){return pts[i][z];});
 for(int j:valid){if(r==k)break;ins([&](int i){return rows[j].z[i];});}
 return r;
}
int main(int argc,char**argv){
 int coeff=argc>1?atoi(argv[1]):3, minr=argc>2?atoi(argv[2]):15;
 const long budget=argc>3?atol(argv[3]):700000;
 vector<P> pts=rays(1), arms=rays(coeff);
 if(pts.size()!=40)return 2;
 vector<Row> rows;
 vector<M> masks;
 unordered_set<M> distinct;
 vector<array<int,40>> evals;
 for(auto a:arms){array<int,40> b;for(int l=0;l<40;l++)b[l]=dot(a,pts[l]);evals.push_back(b);}
 for(size_t i=0;i<arms.size();i++)for(size_t j=i+1;j<arms.size();j++)for(int sign:{-1,1}){
  // Include nonprimitive ratio choices by scaling each primitive ray up to coeff.
  int amax=0,bmax=0;for(int x:arms[i])amax=max(amax,abs(x));for(int x:arms[j])bmax=max(bmax,abs(x));
  for(int ai=1; ai*amax<=coeff;ai++)for(int bj=1; bj*bmax<=coeff;bj++) {
   if(gcd(ai,bj)>1)continue;
   Row row{};int nz=0;
   for(int l=0;l<40;l++){
    int u=ai*evals[i][l],v=sign*bj*evals[j][l];
    if(!u||!v||u==v)row.mask|=M(1)<<l;
    if(u&&u==v){row.z[l]=u;nz++;}
   }
   if(nz&&pc(row.mask)>=minr){
    rows.push_back(row);
    if(distinct.insert(row.mask).second)masks.push_back(row.mask);
   }
  }
 }
 fprintf(stderr,"scout coefficient≤%d projective pts=%zu arms=%zu rows=%zu masks=%zu minrank=%d budget=%ld\n",coeff,pts.size(),arms.size(),rows.size(),masks.size(),minr,budget);
 vector<M> queue=masks;unordered_set<M> seen=distinct;
 long proc=0;int best=0;
 for(size_t pos=0;pos<queue.size()&&proc<budget;pos++){
  M S=queue[pos];
  ++proc;
  vector<int> valid;valid.reserve(5);
  for(unsigned j=0;j<rows.size();j++)if((rows[j].mask&S)==S)valid.push_back(j);
  if(valid.size()+4>=size_t(minr)){
   int q=mat_rank(pts,S,rows,valid);
   if(q>best){best=q;fprintf(stderr,"rank %d at %zu/%zu points %d mask %010llx eligible %zu\n",q,pos+1,queue.size(),pc(S),(unsigned long long)S,valid.size());}
   if(q>=minr){
    printf("WITNESS rank=%d pts=%d S=%llx\n",q,pc(S),(unsigned long long)S);
    for(int i=0;i<40;i++)if(S>>i&1){auto z=pts[i];printf("point %d %d %d %d %d\n",i,z[0],z[1],z[2],z[3]);}
    for(int j:valid){printf("row");for(int i=0;i<40;i++)if(S>>i&1)printf(" %d",int(rows[j].z[i]));printf("\n");}
    return 0;
   }
  }
  for(M R:masks){M T=S&R;if(T!=S&&pc(T)>=minr&&seen.insert(T).second)queue.push_back(T);}
 }
 printf("scout status=%s processed=%ld seen=%zu nontrivial-max-rank=%d\n",size_t(proc)==queue.size()?"EXHAUSTED":"BUDGET",proc,queue.size(),best);
}
