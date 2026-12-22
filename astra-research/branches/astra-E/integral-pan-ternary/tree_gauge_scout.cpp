#include <iostream>
#include <vector>
#include <random>
#include <cmath>
#include <cstdlib>
using namespace std;
struct State {vector<vector<int>> E,P,G;};
int h,d,m;
long long score(const State&S){
 long long t=0;int neg=0,pos=0;
 for(int k=0;k<m;++k)for(int j=0;j<d;++j){auto a=S.E[k][j],b=S.P[k][j];for(int c:{a,b}) if(abs(c)>1)t+=500+(abs(c)-1)*(abs(c)-1)*100;}
 for(int i=0;i<d;++i)for(int j=i+1;j<d;++j) {
  bool clash=0;
  for(int k=0;k<m && !clash;++k)clash=(S.E[k][i]*S.E[k][j]>0);
  if(clash){if((i<=h)==(j<=h))++pos;else++neg;}
 }
 return t+50*neg+53*pos;
}
void move1(State&S,int a,int b,int x){
 for(int i=0;i<d;++i){S.E[a][i]+=x*S.E[b][i];S.P[b][i]-=x*S.P[a][i];}
 for(int i=0;i<m;++i)S.G[a][i]+=x*S.G[b][i];
}
int main(int argc,char**argv){
 h=atoi(argv[1]);d=2*h+1;m=2*h;int count=atoi(argv[2]),seed=atoi(argv[3]);
 State S{vector<vector<int>>(m,vector<int>(d)),vector<vector<int>>(m,vector<int>(d)),vector<vector<int>>(m,vector<int>(m))};
 for(int k=0;k<m;++k){for(auto&a:S.E[k])cin>>a;for(auto&a:S.P[k])cin>>a;S.G[k][k]=1;}
 mt19937 gen(seed);
 long long record=score(S);State best=S;
 auto pretty=[&](int it){cout<<it<<" "<<record<<"\n";for(int k=0;k<m;++k){for(auto x:best.G[k])cout<<x<<" ";cout<<"\n";}cout.flush();};
 pretty(0);
 long long E=record;
 for(int i=1;i<=count;++i){
   const int a=gen()%m,b=gen()%m;if(a==b)continue;int x=(gen()&1)?1:-1;move1(S,a,b,x);
   long long u=score(S);
   double t=(30.+48.*((i%10000)/10000.));
   if(u<=E||generate_canonical<double,53>(gen)<exp((E-u)/t))E=u;else move1(S,a,b,-x);
   if(E<record){record=E;best=S;pretty(i);}
   if(i%10000==0){E=record;S=best;}
 }
}
