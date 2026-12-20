#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <tuple>
#include <vector>
using U=__uint128_t;using I=uint64_t;
struct Span{
 std::array<U,128>B{};int n=0;
 bool push(U x){while(x){I q=I(x>>64);int i=q?127-__builtin_clzll(q):63-__builtin_clzll(I(x));if(!B[i]){B[i]=x;++n;return true;}x^=B[i];}return false;}
 U rem(U x)const{for(int j=127;j>=0;--j)if(x>>j&1)x^=B[j];return x;}
};
int main(){
 int d,e,f,n,dd,ee,cases;std::cin>>d>>e>>f>>n>>dd>>ee>>cases;
 assert(dd*ee<128&&f*dd<=168&&f*ee<=168&&d-dd<=1&&e-ee<=1);
 std::vector<std::array<unsigned,3>>T(n);for(auto&v:T)std::cin>>v[0]>>v[1]>>v[2];
 auto proj=[&](unsigned x,unsigned a){if(!a)return x;int j=31-__builtin_clz(a);if(x>>j&1)x^=a;unsigned z=(1u<<j)-1;return ((x>>(j+1))<<j)|(x&z);};
 auto ab=[&](unsigned x,unsigned y,int b){U z=0;while(x){int i=__builtin_ctz(x);x^=(1u<<i);z|=U(y)<<(i*b);}return z;};
 auto scl2=[&](U x){
  unsigned a=0,b=0,w=(1u<<ee)-1;
  while(x){unsigned y=unsigned(x)&w;x>>=ee;
   if(!y||y==a||y==b||y==(a^b))continue;
   if(!a)a=y;else if(!b)b=y;else return 3;
  }
  return (a!=0)+(b!=0);
 };
 std::mt19937 rng(1231984);std::set<std::pair<unsigned,unsigned>>Seen;
 std::vector<std::tuple<int,int,unsigned,unsigned>>Q;
 std::vector<unsigned>pv{0},pw{0};
 if(d>dd){pv.clear();for(int i=1;i<(1<<d);++i){bool ok=true;for(auto u:T)if(u[0]==unsigned(i))ok=false;if(ok)pv.push_back(i);}}
 if(e>ee){pw.clear();for(int i=1;i<(1<<e);++i){bool ok=true;for(auto u:T)if(u[1]==unsigned(i))ok=false;if(ok)pw.push_back(i);}}
 for(int it=0;it<cases;++it){
  unsigned a=(d>dd?pv[rng()%pv.size()]:0),b=(e>ee?pw[rng()%pw.size()]:0);
  if(!Seen.insert({a,b}).second)continue;
  std::vector<std::array<unsigned,3>>V;std::array<Span,3>R;
  // Independent paired factors: use pair product packed into 128 bits with
  // index transposed when needed? Physical f*dd may exceed 128, use 3 words.
  for(auto u:T)V.push_back({proj(u[0],a),proj(u[1],b),u[2]});
  std::array<Span,3>flat;
  for(int k=0;k<3;++k){
   int i=(k+1)%3,j=(k+2)%3;
   int dim[3]={dd,ee,f};
   bool good=true;
   // Check ≤18 pair columns via coordinate row elimination in coefficient space.
   Span coeff;
   for(int h=0;h<dim[i];++h)for(int g=0;g<dim[j];++g){
    U r=0;for(int t=0;t<n;++t)if((V[t][i]>>h&1)&&(V[t][j]>>g&1))r^=U(1)<<t;
    coeff.push(r);
   }
   if(coeff.n<n){good=false;}
   if(!good)break;
   flat[k].push(1);
  }
  if(!flat[0].n||!flat[1].n||!flat[2].n)continue;
  std::vector<U>Y;Span L;
  for(int k=0;k<f;++k){U x=0;for(auto u:V)if(u[2]>>k&1)x^=ab(u[0],u[1],ee);Y.push_back(x);L.push(x);}
  if(L.n!=f)continue;
  std::vector<U>E{0};
  for(U x:Y){int m=E.size();for(int k=0;k<m;++k)E.push_back(E[k]^x);}
  Span Z;std::vector<U>rank2;
  for(U x:E){int k=scl2(x);if(k==1)Z.push(x);else if(k==2)rank2.push_back(x);}
  int r2=0;for(U x:rank2)r2+=(Z.rem(x)!=0);
  Q.emplace_back(-Z.n,-r2,a,b);
 }
 std::sort(Q.begin(),Q.end(),[](auto a,auto b){
  auto [z0,r0,u0,v0]=a;auto [z1,r1,u1,v1]=b;return std::tuple(-z0,-r0,u0,v0)<std::tuple(-z1,-r1,u1,v1);
 });
 std::cout<<"choices "<<Q.size()<<" / "<<Seen.size()<<"\n";
 for(int i=0;i<int(Q.size())&&i<6;++i){
  auto[z,r,a,b]=Q[i];
  std::cout<<"candidate "<<a<<' '<<b<<" zero_rank "<<-z<<" other_rank2 "<<-r<<"\n";
  std::cout<<dd<<' '<<ee<<' '<<f<<" 0 0 "<<n<<"\n";
  for(auto u:T)std::cout<<proj(u[0],a)<<' '<<proj(u[1],b)<<' '<<u[2]<<"\n";
 }
}
