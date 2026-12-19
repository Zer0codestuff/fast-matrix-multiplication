#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <cstdint>
#include <random>
#include <chrono>
using U=uint64_t;
struct E{
 std::array<U,64>b{};U mask=0;int r=0;
 U red(U x)const{for(U t=x&mask;t;t=x&mask)x^=b[63-__builtin_clzll(t)];return x;}
 bool add(U x){x=red(x);if(!x)return false;int j=63-__builtin_clzll(x);b[j]=x;mask|=U(1)<<j;++r;return true;}
 U solve(U x)const{for(U w=mask;w;w&=w-1){int j=__builtin_ctzll(w);if(__builtin_popcountll(b[j]&x)&1)x^=U(1)<<j;}return x;}
};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
int par(int x){return __builtin_popcount(x)&1;}
int main(int argc,char**argv){
 int m,n,r,b,sz;std::cin>>m>>n>>r>>b>>sz;if(m!=7||n!=8||r!=14)return 3;std::vector<U>S(r),C(sz);for(auto&x:S)std::cin>>x;for(auto&x:C)std::cin>>x;
 E A;std::vector<U>J;for(int i=0;i<r;i++)if(i!=b){J.push_back(S[i]);A.add(S[i]);}
 std::vector<std::vector<unsigned>> supports(1<<m);for(int u=1;u<(1<<m);u++)for(int v=1;v<(1<<n);v++)if(!A.red(flat(u,v,n)))supports[u].push_back(v);
 std::array<std::array<U,8>,128>R{};for(int u=0;u<128;u++)for(int j=0;j<8;j++)R[u][j]=A.red(flat(u,1<<j,n));
 std::unordered_map<U,int> lookup;std::vector<int>I(sz);for(int i=0;i<sz;i++){I[i]=i;lookup[A.red(C[i])]=i;}
 auto find=[&](int i){while(i!=I[i]){I[i]=I[I[i]];i=I[i];}return i;};
 std::array<std::array<int,8>,16>U0{};for(unsigned i=0;i<J.size();i++)for(int j=0;j<8;j++)for(int k=0;k<7;k++)U0[i][j]|=((J[i]>>(k*8+j))&1)<<k;
 std::mt19937_64 g(0x41533230);double cap=argc>=2?std::stod(argv[1]):40;auto start=std::chrono::steady_clock::now();
 int tested=0,allQ=0,invert=0,linked=0;bool complete=true;std::array<uint64_t,65>hist{};
 for(int h=0;h<128;h++){
    if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>cap){complete=false;break;}
    for(int f=(h?1:0);f<(h?128:1);f++){
       if(par(h&f))continue;
       auto trans=[&](int u){return u^(par(u&f)?h:0);};
       bool ok=true;for(int u=1;u<128;u++)if(supports[u].size()!=supports[trans(u)].size()){ok=false;break;}
       if(!ok)continue;++tested;
       E Q;
       for(unsigned r=0;r<J.size();r++){
          std::array<U,56>E0{};
          for(int i=0;i<8;i++){
              int u=trans(U0[r][i]);if(!u)continue;
              for(int j=0;j<8;j++)for(U s=R[u][j];s;s&=s-1)E0[__builtin_ctzll(s)]^=U(1)<<(i*8+j);
          }
          for(U x:E0)Q.add(x);
       }
       int d=64-Q.r;++hist[d];if(!d)continue;
       std::vector<U>Q0;for(U x=~Q.mask;x;x&=x-1)Q0.push_back(Q.solve(x&-x));
       U lim=d<=13?(U(1)<<d):2048;
       for(U z=1;z<lim;z++){
          U v=0,t=d<=13?z:g()&((U(1)<<d)-1);for(;t;t&=t-1)v^=Q0[__builtin_ctzll(t)];
          E B;std::array<int,8>V{};for(int i=0;i<8;i++){V[i]=(v>>(i*8))&255;B.add(V[i]);}++allQ;if(B.r<8)continue;++invert;
          auto f0=[&](U x){U t=0;for(int j=0;j<8;j++){
              int v0=0;for(int k=0;k<7;k++)v0|=((x>>(k*8+j))&1)<<k;
              t^=flat(trans(v0),V[j],n);
          }return t;};
          bool changed=false;for(int i=0;i<sz;i++){
             auto e=lookup.find(A.red(f0(C[i])));if(e==lookup.end())continue;int j=e->second;
             if(find(i)==find(j))continue;I[find(i)]=find(j);++linked;changed=true;
          }
          if(changed)std::cout<<"iso "<<h<<" "<<f<<" "<<v<<" "<<linked<<"\n";
       }
    }
 }
 std::cout<<"DONE "<<complete<<" "<<tested<<" "<<allQ<<" "<<invert<<" "<<linked<<"\n";
 for(unsigned i=0;i<hist.size();i++)if(hist[i])std::cout<<"hist "<<i<<" "<<hist[i]<<"\n";
 for(int i=0;i<sz;i++)std::cout<<"orbit "<<i<<" "<<find(i)<<"\n";
}
