#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <stdexcept>
#include <vector>
using namespace std;
#ifdef GENERAL_REAL
using Coef=float;
#else
using Coef=int;
#endif
using List=vector<pair<int,Coef>>;
struct K{int R;vector<List> u,v,w;vector<int> shift;};
int nsz[3]={49,63,63};
float combine(float* q,int n){while(n>1){int m=0;for(int j=0;j<n;j+=2)q[m++]=j+1<n?q[j]+q[j+1]:q[j];n=m;}return q[0];}
float signedcombine(const List&list,const float* vals){float local[350];int j=0;for(auto [k,sg]:list){
#ifdef GENERAL_REAL
local[j++]=sg*vals[k];
#else
local[j++]=sg>0?vals[k]:-vals[k];
#endif
}return combine(local,j);}
int vshift(int k,int a,int s){return k==0?((a/7+7-s%7)%7)*7+a%7:
 k==1?(a/9)*9+(a%9+9-s/7)%9:((a/7+9-s/7)%9)*7+(a%7+7-s%7)%7;}
void mul1(const K&c,const float* A,const float* B,float *C,int s){
 float AA[49],BB[63],M[315];for(int i=0;i<49;++i)AA[i]=A[vshift(0,i,s)];
 for(int i=0;i<63;++i)BB[i]=B[vshift(1,i,s)];
 for(int r=0;r<c.R;++r)M[r]=signedcombine(c.u[r],AA)*signedcombine(c.v[r],BB);
 for(int z=0;z<63;++z)C[vshift(2,z,s)]=signedcombine(c.w[z],M);
}
void mul2(const K&c,const vector<float>&A,const vector<float>&B,vector<float>&C,bool phase){
 // At the outer level s=0; each child receives either 0 or the precommitted h_r.
 vector<array<float,63>> products(c.R);
 float x[49],y[63],AA[49],BB[63],M[315];
 for(int r=0;r<c.R;++r){
  for(int a=0;a<49;++a){int i=a/7,j=a%7;for(int U=0;U<49;++U)x[U]=A[(U/7*7+i)*49+(U%7*7+j)];AA[a]=signedcombine(c.u[r],x);}
  for(int a=0;a<63;++a){int j=a/9,k=a%9;for(int V=0;V<63;++V)y[V]=B[(V/9*7+j)*81+(V%9*9+k)];BB[a]=signedcombine(c.v[r],y);}
  mul1(c,AA,BB,products[r].data(),phase?c.shift[r]:0);
 }
 for(int z=0;z<63;++z)for(int a=0;a<63;++a){for(int r=0;r<c.R;++r)M[r]=products[r][a];
  C[(z%7*7+a%7)*81+(z/7*9+a/7)]=signedcombine(c.w[z],M);}
}
uint32_t rand32(uint32_t &x){x^=x<<13;x^=x>>17;x^=x<<5;return x;}
int main(){K c;cin>>c.R;c.u.resize(c.R);c.v.resize(c.R);c.w.resize(63);
 for(int k=0;k<3;++k)for(int r=0;r<c.R;++r)for(int j=0;j<nsz[k];++j){Coef x;cin>>x;if(x){if(k==0)c.u[r].push_back({j,x});else if(k==1)c.v[r].push_back({j,x});else c.w[j].push_back({r,x});}}
 c.shift.resize(c.R);for(int &j:c.shift)cin>>j;if(!cin)return 2;
 for(int f=0;f<5;++f)for(int seed=1;seed<=(f?12:2);++seed){
  uint32_t rng=0x9e3779b9u*seed+0x1000193u*f;
  vector<float>A(49*49),B(49*81),S(49*81),P(49*81),standard(49*81);
  auto gen=[&](int side,int i,int j){int x=int(rand32(rng)%2097153u)-1048576;int sign=(rand32(rng)%2)?1:-1;int scale=rand32(rng)%12;
   if(f==0)return x%4;
   if(f==1)return x;
   if(f==2)return sign*(abs(x)>>scale);
   if(f==3)return (side&&!((i+j)%2)?-1:1)*((1<<20)+(x%12));
   return (i+2*j)%5==0?x:x%11;
  };
  for(int i=0;i<49;++i)for(int j=0;j<49;++j)A[i*49+j]=float(gen(0,i,j));
  for(int j=0;j<49;++j)for(int k=0;k<81;++k)B[j*81+k]=float(gen(1,j,k));
  vector<int64_t>gold(49*81);
  for(int i=0;i<49;++i)for(int k=0;k<81;++k){float acc=0;int64_t g=0;for(int j=0;j<49;++j){int a=int(A[i*49+j]),b=int(B[j*81+k]);g+=int64_t(a)*b;acc+=float(a)*float(b);}gold[i*81+k]=g;standard[i*81+k]=acc;}
  mul2(c,A,B,S,false);mul2(c,A,B,P,true);
  cout<<f<<" "<<seed;
  for(auto&v:{S,P,standard}){double peak=0;for(unsigned i=0;i<v.size();++i){double q=v[i];if(!isfinite(q)||abs(q)>=9e18)throw logic_error("unexpected magnitude");
#ifndef GENERAL_REAL
if(trunc(q)!=q)throw logic_error("non-integral ternary output");
#endif
peak=max<double>(peak,abs(q-double(gold[i])));}
#ifndef GENERAL_REAL
if(!f&&peak)throw logic_error("exact sanity failed");
#endif
cout<<" "<<setprecision(17)<<peak;}
  cout<<"\n";
 }
}
