#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <cstdint>
#include <chrono>
using U=uint64_t;
struct Basis{
 std::array<U,64>b{};int r=0;
 U reduce(U x)const{for(int j=63;j>=0;--j)if(b[j]&&(x>>j&1))x^=b[j];return x;}
 bool add(U x){x=reduce(x);if(!x)return false;b[63-__builtin_clzll(x)]=x;++r;return true;}
};
struct B14{
 std::array<unsigned,14>b{};int r=0;
 bool add(unsigned x){while(x){int h=31-__builtin_clz(x);if(!b[h]){b[h]=x;++r;return true;}x^=b[h];}return false;}
};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
U tran(U x,int m,int n){U y=0;for(int i=0;i<m;i++)for(int j=0;j<n;j++)if(x>>(i*n+j)&1)y|=U(1)<<(j*m+i);return y;}
struct R{
 std::array<int,4>b{};
 std::array<int,8>im{};
 std::array<U,256>valid{},nonzero{};
 std::vector<uint16_t>sl;
};
U proj(U x,R const&q,int m,int n){U a=0;for(int i=0;i<m;i++,x>>=n){int w=x&((1<<n)-1);if(w)a^=flat(q.im[i],w,n);}return a;}
int rank1(U x,int m,int n){int last=0,z=(1<<n)-1;for(int i=0;i<m;i++,x>>=n){int w=x&z;if(!w)continue;if(last&&last!=w)return false;last=w;}return true;}
std::vector<R> get(char const*path,std::vector<U>const&S,std::vector<uint16_t>const&Q,int m,int n){
 std::vector<R>R0;std::fstream f(path);std::string l;int a,b;while(std::getline(f,l)){if(l.empty()||l[0]!='E')continue;R r;char e;std::istringstream s(l);s>>e>>a>>b;for(auto&j:r.b)s>>j;int p=0;for(int x:r.b)p|=x&-x;
 for(int i=0;i<m;i++){int x=1<<i;for(int y:r.b){if(x&(y&-y))x^=y;}int z=0,k=0;for(int j=0;j<m;j++)if(!(p>>j&1))z|=((x>>j&1)<<k++);r.im[i]=z;}
 std::vector<U>P0;for(U x:S)P0.push_back(proj(x,r,m,n));std::vector<U>V(1<<14);for(unsigned j=1;j<V.size();j++)V[j]=V[j&(j-1)]^P0[__builtin_ctz(j)];
 for(unsigned j=1;j<V.size();j++)if(Q[j]&&rank1(V[j],m-4,n)){r.valid[j>>6]|=U(1)<<(j&63);if(V[j])r.nonzero[j>>6]|=U(1)<<(j&63);r.sl.push_back(j);}
 R0.push_back(r);}
 return R0;
}
int main(int argc,char**argv){
 if(argc<3)return 2;double cap=argc>=4?std::stod(argv[3]):60;
 int m,n,r,side,k;std::cin>>m>>n>>r;if(m!=7||n!=8||r!=14)return 3;std::vector<U>S(r);for(auto&x:S)std::cin>>x;
 std::vector<U>X(1<<r),Y(1<<r),V;Basis S0;B14 N;
 for(unsigned j=1;j<X.size();j++){
    X[j]=X[j&(j-1)]^S[__builtin_ctz(j)];Y[j]=tran(X[j],m,n);
    if(rank1(X[j],m,n)){S0.add(X[j]);N.add(j);}
 }
 std::vector<uint16_t>Q(X.size());for(unsigned j=1;j<Q.size();j++){unsigned x=j;for(int k=13;k>=0;k--)if(N.b[k]&&(x>>k&1))x^=N.b[k];Q[j]=x;}
 for(U x:S)V.push_back(tran(x,m,n));auto A=get(argv[1],S,Q,m,n),B=get(argv[2],V,Q,n,m);int target=r-N.r;
 std::cout<<"inputs "<<A.size()<<" "<<B.size()<<" zero_rank "<<N.r<<" target "<<target<<"\n";
 auto t0=std::chrono::steady_clock::now();uint64_t tests=0,passed_count=0,passed_rank=0,passed=0;int best=0;std::vector<unsigned>h;unsigned a0=0;bool finished=true;
 for(auto const&a:A){
   if(std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()>cap){finished=false;break;}
   for(auto const&b:B){
      ++tests;h.clear();
      auto const& s0=a.sl.size()<b.sl.size()?a.sl:b.sl;auto const& r0=a.sl.size()<b.sl.size()?b:a;
      for(unsigned j:s0)if(r0.valid[j>>6]>>(j&63)&1)h.push_back(j);
      if(h.size()<(unsigned)target)continue;++passed_count;
      B14 P;for(unsigned j:h)if(P.add(Q[j])&&P.r==target)break;
      if(P.r!=target)continue;++passed_rank;
      B14 Z;int actually=0;
      for(unsigned j:h){
         if((a.nonzero[j>>6]>>(j&63)&b.nonzero[j>>6])&1){
           U v=proj(X[j],a,m,n);U vv=proj(tran(v,m-4,n),b,n,m-4);
           if(!vv)continue;
         }
         ++actually;Z.add(Q[j]);
      }
      best=std::max(best,Z.r);if(Z.r!=target)continue;++passed;
      std::cout<<"PASS "<<actually;for(int j:a.b)std::cout<<" "<<j;for(int j:b.b)std::cout<<" "<<j;std::cout<<"\n";
   }
   ++a0;
 }
 std::cout<<"DONE "<<a0<<" "<<tests<<" "<<passed_count<<" "<<passed_rank<<" "<<passed<<" "<<best<<" "<<finished<<"\n";
}
