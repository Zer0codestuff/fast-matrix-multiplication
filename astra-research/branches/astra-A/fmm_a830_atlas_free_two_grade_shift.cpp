#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=__uint128_t;using I=uint64_t;
struct Sp{
 std::array<U,128>B{};std::vector<int>k;int n=0;
 U red(U x)const{for(int j:k)if(x>>j&1)x^=B[j];return x;}
 bool push(U x){
  x=red(x);if(!x)return false;
  I q=I(x>>64);int j=q?127-__builtin_clzll(q):63-__builtin_clzll(I(x));B[j]=x;
  k.insert(std::lower_bound(k.begin(),k.end(),j,std::greater<int>()),j);++n;return true;
 }
 std::vector<U> words()const{
  std::vector<U>V{0};
  for(int j:k){int m=V.size();for(int i=0;i<m;++i)V.push_back(V[i]^B[j]);}
  return V;
 }
};
struct F{unsigned u,v,s,t;int rank;};
struct D1{Sp inner;U rep=0;};
int main(int argc,char**argv){
 int d,e,f,a,b,n;std::cin>>d>>e>>f>>a>>b>>n;
 std::vector<std::array<unsigned,3>>T(n);for(auto&v:T)std::cin>>v[0]>>v[1]>>v[2];
 assert(f>=10&&f<=14&&d*e<128&&n==14&&a&&b);
 int fixed=(argc>1?std::stoi(argv[1]):-1),secs=(argc>2?std::stoi(argv[2]):55),cap=(argc>3?std::stoi(argv[3]):13);
 auto now=std::chrono::steady_clock::now();
 auto timeup=[&]{return std::chrono::steady_clock::now()-now>std::chrono::seconds(secs);};
 auto ab=[&](unsigned x,unsigned y){U z=0;while(x){int i=__builtin_ctz(x);x^=(1u<<i);z|=U(y)<<(i*e);}return z;};
 auto factor=[&](U x){
  unsigned u=0,v=0,s=0,t=0,M=(1u<<e)-1;
  for(int i=0;x;++i,x>>=e){
   unsigned y=unsigned(x)&M;if(!y)continue;
   if(!v)v=y;
   if(y==v){u|=1u<<i;continue;}
   if(!t)t=y;
   if(y==t)s|=1u<<i;
   else if(y==(v^t)){u|=1u<<i;s|=1u<<i;}
   else return F{0,0,0,0,3};
  }
  return F{u,v,s,t,(v!=0)+(t!=0)};
 };
 auto pairs=[&](F F0,auto fn){
  auto [u,v,s,t,r]=F0;
  if(r==2){
   fn(ab(u,v),ab(s,t));
   fn(ab(u,v^t),ab(u^s,t));
   fn(ab(u^s,v),ab(s,v^t));
  }else if(r==1){
   for(unsigned x=1;x<(1u<<e);++x)if(x<(x^v))fn(ab(u,x),ab(u,x^v));
   for(unsigned x=1;x<(1u<<d);++x)if(x<(x^u))fn(ab(x,v),ab(x^u,v));
  }
 };
 std::vector<U>Y(f);
 for(int j=0;j<f;++j)for(auto x:T)if(x[2]>>j&1)Y[j]^=ab(x[0],x[1]);
 int yes=0,no=0,unknown=0;
 for(int p=0;p<(1<<e);++p){
  if(fixed>=0&&p!=fixed)continue;
  if(timeup())break;
  Sp L;
  for(int i=0;i<f;++i)L.push(Y[i]^((a>>i&1)?ab(b,p):0));
  int qleft=cap-L.n;
  if(qleft<0){++no;std::cout<<"p "<<p<<" no flatten\n";continue;}
  if(qleft>2){++unknown;std::cout<<"p "<<p<<" unknown rankdrop\n";continue;}
  auto V=L.words();
  Sp Z0;std::vector<std::pair<U,F>>rank2;
  for(U x:V){
   F F0=factor(x);
   if(F0.rank==1)Z0.push(x);
   if(F0.rank==2)rank2.push_back({x,F0});
  }
  std::map<U,D1>G;
  for(auto&[x,F0]:rank2){
   U r=Z0.red(x);if(!r)continue;
   pairs(F0,[&](U u,U v){
    U g=L.red(u);assert(g==L.red(v)&&g);
    auto &W=G[g];W.rep=u;W.inner.push(r);
   });
  }
  int need=L.n-Z0.n,maxgain=0,lines=0,planes=0,queries=0;
  bool found=(need==0),complete=true;std::array<U,3>witness{};
  std::map<U,U>reps;
  auto find=[&](U g){
   if(G.contains(g))return G.at(g).rep;
   auto f=reps.find(g);if(f!=reps.end())return f->second;
   ++queries;
   for(U x:V)if(factor(x^g).rank==1){reps[g]=x^g;return x^g;}
   reps[g]=0;return U(0);
  };
  if(qleft>=1&&!found)for(auto&[g,v]:G){
   ++lines;maxgain=std::max(maxgain,v.inner.n);
   if(v.inner.n>=need){found=true;witness={g,0,0};break;}
  }
  if(qleft>=2&&!found){
   for(auto &[g,v]:G){
    if(found)break;
    for(auto &[h,w]:G){
     if(g>=h)continue;
     ++planes;Sp B=v.inner;
     for(int k:w.inner.k)B.push(w.inner.B[k]);
     U s=g^h;
     if(G.contains(s))for(int k:G.at(s).inner.k)B.push(G.at(s).inner.B[k]);
     maxgain=std::max(maxgain,B.n);
     if(B.n<need&&B.n+1>=need){
      U z=find(s);
      if(z&&B.push(Z0.red(v.rep^w.rep^z)))maxgain=std::max(maxgain,B.n);
     }
     if(B.n>=need){found=true;witness={g,h,s};break;}
    }
   }
   for(auto &[g,v]:G){
    if(found||v.inner.n+1<need)continue;
    for(U x:V){
     F W=factor(x^g);
     if(W.rank>2)continue;
     pairs(W,[&](U u,U w){
      if(found)return;
      U h=L.red(u),s=L.red(w);
      assert((h^s)==g);
      if(!h||!s)return;
      if(v.inner.red(Z0.red(v.rep^u^w))){found=true;witness={g,h,s};}
     });
     if(found)break;
    }
   }
   if(!found&&need<=1){complete=false;}
  }
  if(found)++yes;else if(complete)++no;else ++unknown;
  std::cout<<"p "<<p<<" "<<(found?"yes":complete?"no":"unknown")<<" left "<<qleft<<" zero "<<Z0.n<<" need "<<need
    <<" productive "<<G.size()<<" lines "<<lines<<" pairs "<<planes<<" queries "<<queries<<" max lower "<<maxgain<<"\n";
  if(found){
   Sp W;std::vector<U>C;
   std::set<U>R{0,witness[0],witness[1],witness[2]};
   for(U g:R)for(U x:V)if(factor(x^g).rank==1&&W.push(x^g))C.push_back(x^g);
   assert(W.n<=cap);for(int j:L.k)assert(!W.red(L.B[j]));
   std::cout<<"basis "<<p;for(U x:C)std::cout<<' '<<I(x>>64)<<':'<<I(x);std::cout<<"\n";
  }
 }
 std::cout<<"FINAL counts "<<yes<<' '<<no<<' '<<unknown<<"\n";
}
