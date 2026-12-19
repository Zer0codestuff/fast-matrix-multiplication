// Exact orbit certificate for the split integer LITA scheme.
// Verifies the two term-multiset generators independently of the constructor.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using I=int64_t;
struct Term {
  std::array<std::vector<std::pair<int,I>>,3> v;
  I s;
  auto operator<=>(const Term&) const = default;
};
struct Entry{unsigned t;I w;};
struct Block {
  I a=0,b=0,c=0,d=0;
  auto operator<=>(const Block&)const=default;
  Block operator+(Block q)const{return {a+q.a,b+q.b,c+q.c,d+q.d};}
  Block operator*(Block q)const{return {a*q.a+b*q.c,a*q.b+b*q.d,c*q.a+d*q.c,c*q.b+d*q.d};}
  Block scale(I x)const{return {x*a,x*b,x*c,x*d};}
};
void normalize(Term& t){
  for(auto& q:t.v){
    std::sort(q.begin(),q.end());
    I g=0;for(auto [i,w]:q)g=std::gcd(g,w);
    if(q.front().second<0)g=-g;
    t.s*=g;
    for(auto& [i,w]:q)w/=g;
  }
}
int main() {
  std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
  std::string magic;int n,m,p,R;
  if(!(std::cin>>magic>>n>>m>>p>>R)||magic!="FMMQ1"||n!=m||n!=p||n<6||n>128||n%2||R<1||R>n*n*n)return 1;
  int N=n*n,D=n/2+1;
  std::vector<Term>T(R);
  __int128 bound=0;
  for(auto&t:T){
    I d;if(!(std::cin>>t.s>>d)||d!=1||t.s==0||t.s < -1000000000||t.s>1000000000)return 2;
    __int128 a=std::abs(t.s);
    for(auto& q:t.v){
      int c,last=-1;I b=0;
      if(!(std::cin>>c)||c<1||c>N)return 3;
      while(c--){
        int i;I w;if(!(std::cin>>i>>w)||i<=last||i>=N||w==0||w < -1000000000||w>1000000000)return 4;
        last=i;b=std::max(b,std::abs(w));q.emplace_back(i,w);
      }
      a*=b;
    }
    bound+=a;
  }
  std::string extra;
  if(std::cin>>extra||bound>std::numeric_limits<I>::max())return 5;
  for(auto&t:T)normalize(t);
  std::sort(T.begin(),T.end());
  // Signed macro labels occur in the two ordered sign classes. Each
  // with its simultaneous pair of physical fine labels.
  const int K=n/4;
  if (n%4||K<2) return 11;
  for(int g=0;g<4;++g){
    std::vector<int>P(n);std::iota(P.begin(),P.end(),0);
    for(int k=0;k<K;++k){
      int j=g%2?(k+1)%K:(k<2 ? 1-k : k);
      for(int f=0;f<2;++f) P[g/2*K+f*(2*K)+k]=g/2*K+f*(2*K)+j;
    }
    auto U=T;
    for(auto&t:U){
      for(auto&q:t.v)for(auto& [i,w]:q)i=P[i/n]*n+P[i%n];
      normalize(t);
    }
    std::sort(U.begin(),U.end());
    if(U!=T)return 12+g;
  }
  std::array<std::vector<std::vector<Entry>>,3> incidence;
  for(auto& q:incidence)q.resize(N);
  for(unsigned t=0;t<T.size();++t){
    for(int k=0;k<3;++k)for(auto[i,u]:T[t].v[k])incidence[k][i].push_back({t,u});
  }
  auto find=[](const auto& V,int j){
    auto it=std::lower_bound(V.begin(),V.end(),j,[](auto x,int y){return x.first<y;});
    return it!=V.end()&&it->first==j ? it->second : 0;
  };
  std::array<int,6>x{};
  std::array<uint64_t,7>fall{1};
  for(int b=1;b<=6;++b) fall[b]=b<=K?fall[b-1]*(K+1-b):0;
  uint64_t reps=0,coefficients=0,ones=0,violations=0;
  std::function<void(int,int,int)>visit=[&](int pos,int u,int v){
    if(pos<6){
      for(int s=0;s<2;++s){
        int b=s?v:u;
        for(int k=0;k<=b&&k<K;++k)for(int f=0;f<2;++f){
          x[pos]=s*K+f*(2*K)+k;
          visit(pos+1,u+(s==0&&k==b),v+(s==1&&k==b));
        }
      }
      return;
    }
    ++reps;uint64_t mult=fall[u]*fall[v];coefficients+=mult;
    int xyz[3]={x[0]*n+x[1],x[2]*n+x[3],x[4]*n+x[5]};
    bool w=x[1]==x[2]&&x[3]==x[4]&&x[5]==x[0];
    int k=0;for(int a=1;a<3;++a)if(incidence[a][xyz[a]].size()<incidence[k][xyz[k]].size())k=a;
    int a=(k+1)%3,c=(k+2)%3;I z=0;
    for(auto[j,v]:incidence[k][xyz[k]]){
      const auto&t=T[j];
      I u=find(t.v[a],xyz[a]);
      if(u)z+=t.s*v*u*find(t.v[c],xyz[c]);
    }
    if(z!=w&&++violations<=8)std::cerr<<"Mismatch at "<<xyz[0]<<' '<<xyz[1]<<' '<<xyz[2]<<": "<<z<<" != "<<w<<'\n';
    if(z)ones+=mult;
  };
  visit(0,0,0);
  unsigned trials=0;
  if(bound*64*static_cast<__int128>(N)*N*N<static_cast<__int128>(std::numeric_limits<I>::max())){
    std::mt19937_64 g(0x7312776ULL);
    for(int q=0;q<3;++q){
      auto r=[&](){return I(g()%5)-2;};
      std::vector<Block>A(N),B(N),C(N),W(N);
      for(auto& x:A)x={r(),r(),r(),r()};
      for(auto& x:B)x={r(),r(),r(),r()};
      for(const auto&t:T) {
        Block a{},b{};
        for(auto[i,u]:t.v[0])a=a+A[i].scale(u);
        for(auto[i,u]:t.v[1])b=b+B[i].scale(u);
        Block f=a*b;
        for(auto[i,u]:t.v[2]){int j=(i%n)*n+i/n;C[j]=C[j]+f.scale(u*t.s);}
      }
      for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int k=0;k<n;++k)W[i*n+k]=W[i*n+k]+A[i*n+j]*B[j*n+k];
      if(C!=W)return 8;
      ++trials;
    }
  }
  std::cout<<"{\"n\":"<<n<<",\"terms\":"<<R<<",\"symmetry_generators_verified\":4,\"macro_vertices_per_sign\":"<<K
  <<",\"orbit_representatives\":"<<reps<<",\"coefficient_checks\":"<<coefficients<<",\"nonzero_coefficients\":"<<ones
  <<",\"violating_orbits\":"<<violations<<",\"exact_abs_bound\":"<<I(bound)<<",\"noncommuting_block_trials\":"<<trials<<"}\n";
  return coefficients!=uint64_t(N)*N*N||ones!=uint64_t(n)*n*n||violations!=0;
}

