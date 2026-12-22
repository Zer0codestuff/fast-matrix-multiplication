#include <algorithm>
#include <array>
#include <iostream>
#include <random>
#include <vector>
#include <numeric>
#include <cstdlib>
#include <string>
using namespace std;
int pp=101;
int norm(int x){x%=pp;return x<0?x+pp:x;}
int inv(int x){int o=1;for(int e=pp-2;e;e/=2,x=x*x%pp)if(e%2)o=o*x%pp;return o;}
struct Model{
 int t, kind, shift, edge, bb,cc,dd,ee,bc,ac,dc,ec, ff;
};
vector<vector<pair<int,int>>> mat(Model z){
 int t=z.t,n=3*t+1,h=3*t;vector<vector<pair<int,int>>> M(n);
 auto set=[&](int a,int b,int x){if(x)M[a].emplace_back(b,norm(x));};
 for(int i=0;i<t;i++){
     set(i,t+i,1);       // V_i -> W_i
     set(2*t+i,i,1);      // W_i -> N_i
     set(t+i,2*t+i,1);    // N_i -> V_i
 }
 for(int i=0;i<t;i++){
     int j=i+z.shift;
     if(j>=0&&j<t)set(2*t+j,2*t+i,1);
     else if(z.kind==1||z.kind==3)set(2*t+(j+t)%t,2*t+i,z.edge);
     if(z.kind==2||z.kind==3)set(2*t+i,2*t+i,i+1);
     if(z.kind==4&&i+1<t)set(2*t+i+1,2*t+i,i+1);
     if(z.kind==4&&i>0)set(2*t+i-1,2*t+i,t-i);
 }
 if(z.bb>=0)set(h,2*t+z.bb,z.bc);
 if(z.cc>=0)set(z.cc,h,z.ac);
 if(z.dd>=0)set(t+z.dd,h,z.dc);
 if(z.ee>=0)set(2*t+z.ee,h,z.ec);
 set(h,h,z.ff);
 return M;
}
bool test(Model z){
 int t=z.t,n=3*t+1,m=2*t;
 vector<vector<int>> A(n,vector<int>(m)); for(int i=0;i<m;i++)A[i][i]=1;
 vector<vector<int>> cols(m*m,vector<int>(n+1));
 auto M=mat(z);
 for(int k=0;k<n;k++){
   for(int i=0;i<m;i++)for(int j=0;j<m;j++)cols[i*m+j][k]=A[i][j];
   vector<vector<int>> B(n,vector<int>(m));
   for(int i=0;i<n;i++)for(auto [j,w]:M[i])for(int c=0;c<m;c++)B[i][c]=(B[i][c]+w*A[j][c])%pp;
   A.swap(B);
 }
 for(int i=0;i<t;i++)cols[i*m+i][n]=1;
 vector<vector<int>> piv(n);
 for(vector<int> a:cols){
   bool found=false;
   for(int i=0;i<n;i++)if(int x=a[i]){
     if(piv[i].empty()){
         int iv=inv(x);for(int j=i;j<=n;j++)a[j]=a[j]*iv%pp;
         piv[i]=a;found=true;break;
     }
     for(int j=i;j<=n;j++)a[j]=norm(a[j]-x*piv[i][j]);
   }
   if(!found&&a[n])return false;
 }
 vector<int> coeff(n);
 for(int i=n-1;i>=0;i--)if(!piv[i].empty()){
    int v=piv[i][n];
    for(int j=i+1;j<n;j++)v=norm(v-piv[i][j]*coeff[j]);
    coeff[i]=v;
 }
 cout<<"FOUND char="<<pp<<" t="<<t<<" kind="<<z.kind<<" shift="<<z.shift<<" edge="<<z.edge
     <<" b="<<z.bb<<" c="<<z.cc<<" d="<<z.dd<<" e="<<z.ee<<" "
     <<z.bc<<" "<<z.ac<<" "<<z.dc<<" "<<z.ec<<" "<<z.ff<<" coeff";
 for(int v:coeff)cout<<" "<<v;cout<<endl;
 return true;
}
int main(int argc,char**argv){
 int t=argc>1?atoi(argv[1]):8;pp=argc>2?atoi(argv[2]):101;
 int steps=argc>3?atoi(argv[3]):70000;
 mt19937 gen(7301); int tried=0;
 for(int k=0;k<5;k++)for(int sh:{-1,1})for(int b=0;b<t;b++)for(int c=0;c<t;c++)for(int f:{0,1,-1}){
    Model z{t,k,sh,1,b,c,-1,-1,1,1,0,0,f};tried++;if(test(z))return 0;
 }
 for(int it=0;it<steps;it++){
    auto at=[&](){return int(gen()%(t+1))-1;};
    auto sc=[&](){return int(gen()%5)-2;};
    Model z{t,int(gen()%5),gen()%2?1:-1,sc(),at(),at(),at(),at(),sc(),sc(),sc(),sc(),sc()};
    tried++;if(test(z))return 0;
 }
 cout<<"NONE char="<<pp<<" t="<<t<<" "<<tried<<endl;
}
