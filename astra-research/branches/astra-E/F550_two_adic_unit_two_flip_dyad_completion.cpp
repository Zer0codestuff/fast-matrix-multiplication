#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=uint64_t;
struct T{std::array<U,3>x;};
static int dim[]={12,48,16};
bool active(const std::vector<T>&v){for(const auto&t:v)for(U x:t.x)if(!x)return false;return true;}
void flip(T&a,T&b,int k,int l){assert(a.x[k]==b.x[k]);int m=3-k-l;a.x[l]^=b.x[l];b.x[m]^=a.x[m];}

struct Rank{int rank;U low=0,high=0;};
Rank rank2_cert(const std::vector<T>&v,int k){
 int p=(k+1)%3,q=(k+2)%3,D=dim[p]*dim[q],nb=(D+63)/64;std::array<std::array<U,12>,768>T{};
 std::array<U,768>L{},H{};Rank r{0,0,0};
 for(int h=0;h<int(v.size());++h){const auto&a=v[h];std::array<U,12> z{};U lo=(h<64?U(1)<<h:0),hi=(h>=64?U(1)<<(h-64):0);
  for(U x=a.x[p];x;x&=x-1){int i=__builtin_ctzll(x);for(U y=a.x[q];y;y&=y-1){int s=i*dim[q]+__builtin_ctzll(y);z[s/64]^=U(1)<<(s%64);}}
  bool ok=false;
  for(int j=nb-1;j>=0&&!ok;--j)while(z[j]){int s=(63-__builtin_clzll(z[j]))+64*j;if(!T[s][j]){T[s]=z;L[s]=lo;H[s]=hi;ok=true;break;}for(int h=0;h<=j;++h)z[h]^=T[s][h];lo^=L[s];hi^=H[s];}
  if(ok)++r.rank;else{r.low=lo;r.high=hi;}
 }
 return r;
}
int rank2(const std::vector<T>&v,int k){return rank2_cert(v,k).rank;}
bool removable_pair(const std::vector<T>&v,int k,Rank a){
 if(a.rank==int(v.size()))return false;
 assert(a.rank==int(v.size())-1);
 std::vector<U> terms;
 for(int h=0;h<int(v.size());++h){bool bit=h<64?((a.low>>h)&1):((a.high>>(h-64))&1);
  if(bit){if(std::find(terms.begin(),terms.end(),v[h].x[k])!=terms.end())return true;terms.push_back(v[h].x[k]);}
 }
 return false;
}
bool ok(const std::vector<T>&v){
 bool x[12][48][16]={};for(const auto&t:v)for(int i=0;i<12;++i)if(t.x[0]>>i&1)for(int j=0;j<48;++j)if(t.x[1]>>j&1)for(int k=0;k<16;++k)if(t.x[2]>>k&1)x[i][j][k]^=1;
 for(int i=0;i<12;++i)for(int j=0;j<48;++j)for(int k=0;k<16;++k)if(x[i][j][k]!=((i%6==j/8)&&(j%8==k/2)&&(k%2==i/6)))return false; return true;
}
int main(int argc,char**argv){
 assert(argc==4);
 std::ifstream fs(argv[1]);int ns;fs>>ns;std::vector<std::vector<T>> S;
 for(int n=0;n<ns;++n){int r;fs>>r;std::vector<T>A(r);for(auto&t:A)for(int k=0;k<3;++k)for(int j=0;j<dim[k];++j){int x;fs>>x;if(x&1)t.x[k]^=U(1)<<j;}assert(active(A)&&ok(A));S.push_back(A);}
 int sid=atoi(argv[2]);auto A=S.at(sid);int R=A.size();long long raw1=0,even1=0,dep1=0,raw2=0,even2=0,dep2=0;int min1=99,min2=99;long long low2=0, pair2=0;std::ofstream f(argv[3]);
 for(int i=0;i<R;++i)for(int j=0;j<R;++j)if(i!=j)for(int k=0;k<3;++k){
  auto X=A;T z=A[i];z.x[k]=A[j].x[k];X[i].x[k]^=z.x[k];X.push_back(z);
  for(int l=0;l<3;++l)if(l!=k){auto B=X;flip(B[R],B[j],k,l);++raw1;
   if(!active(B)){++even1;continue;}
   int r1=99;for(int u=0;u<3;++u)r1=std::min(r1,rank2(B,u));int m=(R+1-r1);min1=std::min(min1,r1);
   if(m){++dep1;if(dep1<2048)f<<"first "<<i<<' '<<j<<' '<<k<<' '<<l<<' '<<m<<'\n';}
   for(int a=1;a<=R;++a)for(int b=0;b<a;++b)for(int e=0;e<3;++e)if(B[a].x[e]==B[b].x[e])
    for(int h=0;h<3;++h)if(h!=e){auto C=B;flip(C[a],C[b],e,h);++raw2;
      if(!active(C)){++even2;continue;}
      int r2=99;bool removable=false;for(int u=0;u<3;++u){auto rr=rank2_cert(C,u);r2=std::min(r2,rr.rank);if(rr.rank>=R)removable|=removable_pair(C,u,rr);}int n=(R+1-r2);min2=std::min(min2,r2);if(r2<=73)++low2;if(removable)++pair2;
      if(n){++dep2;if(dep2<2048)f<<"second "<<i<<' '<<j<<' '<<k<<' '<<l<<' '<<a<<' '<<b<<' '<<e<<' '<<h<<' '<<n<<'\n';}
    }
  }
 }
 std::cout<<sid<<" raw1="<<raw1<<" even1="<<even1<<" dep1="<<dep1<<" raw2="<<raw2<<" even2="<<even2<<" dep2="<<dep2<<" min1="<<min1<<" min2="<<min2<<" low2="<<low2<<" removable2="<<pair2<<'\n';
}
