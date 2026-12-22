#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <algorithm>
#include <numeric>
using Vec=std::array<int,4>;using Col=std::array<int,16>;
struct M {Vec v;int det()const{return v[0]*v[3]-v[1]*v[2];}
 M inv()const{int z=det();return {{v[3]*z,-v[1]*z,-v[2]*z,v[0]*z}};}
 M tr()const{return {{v[0],v[2],v[1],v[3]}};}
 M operator*(M x)const{return {{v[0]*x.v[0]+v[1]*x.v[2],v[0]*x.v[1]+v[1]*x.v[3],v[2]*x.v[0]+v[3]*x.v[2],v[2]*x.v[1]+v[3]*x.v[3]}};}
};
struct B {
 int p,*inv,d=0;
 std::array<Col,16> b{};
 B(int p,int *iv):p(p),inv(iv){}
 void add(Col x) {
  for(int j=0;j<16;j++)x[j]=((x[j]%p)+p)%p;
  for(int j=0;j<16;j++)if(x[j]){
   if(!b[j][j]){int z=inv[x[j]];for(int u=j;u<16;u++)x[u]=x[u]*z%p;b[j]=x;d++;return;}
   int z=x[j];for(int u=j;u<16;u++)x[u]=(x[u]+p*p-z*b[j][u])%p;
  }
 }
};
Col dyad(Vec x,Vec y){Col A;for(int i=0;i<4;i++)for(int j=0;j<4;j++)A[4*i+j]=x[i]*y[j];return A;}
int main(int argc,char **argv){
 if(argc!=2)return 2;int p=std::atoi(argv[1]);int inv[293]={};
 for(int i=1;i<p;i++)for(int j=1;j<p;j++)if((i*j)%p==1)inv[i]=j;
 std::vector<M>G;
 for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++)for(int c=-1;c<=1;c++)for(int d=-1;d<=1;d++){
  M x{{a,b,c,d}};int f=0;for(int z:x.v)if(z){f=z;break;}
  if(f==1&&std::abs(x.det())==1)G.push_back(x);
 }
 constexpr std::array<M,7> V={M{{1,0,0,1}},M{{1,0,0,0}},M{{0,1,0,-1}},M{{-1,0,1,0}},M{{0,0,0,1}},M{{1,1,0,0}},M{{0,0,1,1}}};
 constexpr std::array<M,7> W={M{{1,0,0,1}},M{{0,0,1,-1}},M{{0,1,0,1}},M{{1,0,1,0}},M{{-1,1,0,0}},M{{0,0,0,1}},M{{1,0,0,0}}};
 constexpr Vec nativeC[3][2][2]={
  {{{1,0,0,0},{-1,-1,-1,-1}},{{-1,-1,0,0},{0,0,-1,0}}},
  {{{1,0,0,0},{-1,1,1,-1}},{{-1,1,0,0},{0,0,1,0}}},
  {{{1,0,0,0},{1,1,-1,-1}},{{1,1,0,0},{0,0,1,0}}}
 };
 constexpr Vec delta[2]={{1,0,0,0},{0,0,1,0}};
 const int n=G.size();
 for(int k=0;k<3;k++){
  int trivial=0,passed=0,rays=0,two=0;
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++){
   B S(p,inv);
   std::array<Vec,7> Q;
   for(int i=0;i<7;i++){
    Vec x=(G[b].tr()*V[i]*G[c].inv().tr()).v,y=(G[a].inv()*W[i]*G[c]).v;Q[i]=y;S.add(dyad(x,y));
   }
   if(S.d!=7)return 3;
   int ok=0;
   for(int j=0;j<2;j++){
    Col target=dyad(delta[j],nativeC[k][j][0]);
    B T=S;T.add(target);
    if(T.d==7){trivial++;continue;}
    int got=0;
    for(int a0=1;a0<=5;a0++)for(int b0=-5;b0<=5;b0++){
     if(!b0||std::gcd(a0,std::abs(b0))!=1)continue;
     Vec J;for(int j0=0;j0<4;j0++)J[j0]=a0*nativeC[k][j][0][j0]+b0*nativeC[k][j][1][j0];
     B V0=S;
     for(int u=0;u<4;u++){Vec a0{};a0[u]=1;V0.add(dyad(a0,J));}
     int old=V0.d;V0.add(target);
     if(V0.d==old){std::printf("hit %d %d %d %d %d %d %d\n",k,a,b,c,j,a0,b0);got++;}
    }
    if(got){ok++;rays+=got;}
   }
   if(ok)passed++;
   if(ok>1)two++;
  }
  std::printf("complete %d %d gauges %d trivial_families %d nontrivial_gauges %d two_planes %d rays %d\n",p,k,n*n*n,trivial,passed,two,rays);
 }
}
