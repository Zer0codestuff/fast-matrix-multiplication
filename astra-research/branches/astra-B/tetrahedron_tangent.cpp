#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
constexpr int P=65521,dim=48,m=dim*dim*dim;
using I=int64_t;
struct Term{array<array<int,3>,3> ix,sg;};
struct Column{array<int,9> row,coef;};
int powp(int a,int b){int q=1;while(b){if(b&1)q=(I)q*a%P;a=(I)a*a%P;b>>=1;}return q;}
int id(int a,int i,int j){assert(i!=j);return 12*a+3*i+j-(j>i);}
vector<Term> build(){
 vector<Term> T;
 for(int u=0;u<4;++u)for(int v=u+1;v<4;++v)for(int w=v+1;w<4;++w)for(int rev=0;rev<2;++rev){
  array<int,3> A={u,rev?w:v,rev?v:w};
  for(int b:{0,3}){
   Term q;
   for(int f=0;f<3;++f)for(int h=0;h<3;++h){
    q.ix[f][h]=id(b,A[h],A[(h+1)%3]);q.sg[f][h]=(b==3&&f==2)?-1:1;
   }
   T.push_back(q);
   for(int s=0;s<3;++s){
    for(int f=0;f<3;++f){
     int i=(s-f+3)%3,j=(i+1)%3,k=(i+2)%3,a=b==0?2:1,c=b==0?1:2;
     q.ix[f]={id(b,A[i],A[j]),id(a,A[j],A[k]),id(c,A[k],A[i])};
     int g=(b==3&&f==2)?-1:1;q.sg[f]={-g,g,g};
    }
    T.push_back(q);
   }
  }
 }
 assert(T.size()==64);return T;
}
vector<Column> jac(){
 vector<Column> B;
 for(auto Q:build())for(int f=0;f<3;++f)for(int x=0;x<dim;++x){
  if(f<2&&x==Q.ix[f][0])continue;
  const int p=(f+1)%3,q=(f+2)%3;Column C;int h=0;
  for(int i=0;i<3;++i)for(int j=0;j<3;++j){
   array<int,3> V;V[f]=x;V[p]=Q.ix[p][i];V[q]=Q.ix[q][j];
   C.row[h]=(V[0]*dim+V[1])*dim+V[2];C.coef[h++]=Q.sg[p][i]*Q.sg[q][j];
  }
  B.push_back(C);
 }
 assert(B.size()==9088);return B;
}
vector<int> bm(const vector<int>& A){
 vector<int>C{1},B{1};int L=0,l=1,b=1;
 for(int i=0;i<(int)A.size();++i){
  I sum=A[i];for(int j=1;j<=L;++j)sum+=(I)C[j]*A[i-j];
  int d=sum%P;if(!d){++l;continue;}
  auto T=C;int c=(I)d*powp(b,P-2)%P;
  C.resize(max(C.size(), B.size()+l));
  for(int j=0;j<(int)B.size();++j){int x=(I)c*B[j]%P;x=C[j]-x;C[j]=x<0?x+P:x;}
  if(2*L<=i){L=i+1-L;B=T;b=d;l=1;}else ++l;
 }
 C.resize(L+1);return C;
}
int main(int argc,char**argv){
 const int seed=argc>1?atoi(argv[1]):381;const auto t0=chrono::steady_clock::now();
 auto C=jac();const int n=C.size();vector<int> x(n),y(n),z(n),D(m),tmp(m),A;mt19937 R(seed);
 for(int i=0;i<n;++i)x[i]=R()%P,y[i]=R()%P;
 for(int&d:D)d=(R()%(P-1))+1;
 auto step=[&](const vector<int>& x,vector<int>& z){
  fill(tmp.begin(),tmp.end(),0);
  for(int j=0;j<n;++j){auto &q=C[j];for(int k=0;k<9;++k)tmp[q.row[k]]+=q.coef[k]*x[j];}
  for(int j=0;j<m;++j){int a=tmp[j];if(a){a%=P;if(a<0)a+=P;tmp[j]=(I)a*D[j]%P;}}
  for(int j=0;j<n;++j){auto &q=C[j];int a=0;for(int k=0;k<9;++k)a+=q.coef[k]*tmp[q.row[k]];a%=P;z[j]=a<0?a+P:a;}
 };
 for(int i=0;i<2*n+12;++i){
  I q=0;for(int j=0;j<n;++j)q+=(I)y[j]*x[j];A.push_back(q%P);step(x,z);x.swap(z);
  if(i%3000==0)cerr<<"Krylov "<<i<<"/"<<2*n+12<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<"\n";
 }
 auto B=bm(vector<int>(A.begin(),A.begin()+2*n));int L=B.size()-1;
 for(int i=2*n;i<(int)A.size();++i){I x=A[i];for(int j=1;j<=L;++j)x+=(I)B[j]*A[i-j];assert(x%P==0);}
 unsigned long long dig=1469598103934665603ULL;
 for(int x:A)dig=(dig^(unsigned int)x)*1099511628211ULL;
 cout<<R"({"modulus":)"<<P<<R"(,"seed":)"<<seed<<R"(,"tensor_products":64,"gauge_fixed_variables":)"<<n
     <<R"(,"field_recurrence_degree":)"<<L<<R"(,"constant_term":)"<<B.back()
     <<R"(,"observations":)"<<A.size()<<R"(,"digest_fnv64":)"<<dig
     <<R"(,"seconds":)"<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<"}\n";
}
