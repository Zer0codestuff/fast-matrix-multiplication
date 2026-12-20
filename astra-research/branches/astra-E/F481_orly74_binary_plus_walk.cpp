#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using U=uint64_t;
struct T{std::array<U,3>x;};
static std::mt19937_64 gen;
int ri(int n){return gen()%n;}
int lz(U q){return q?63-__builtin_clzll(q):-1;}
void clean(std::vector<T>&v){
 for(bool ch=true;ch;){
   ch=false;
   for(int i=0;i<int(v.size());++i) if(!v[i].x[0]||!v[i].x[1]||!v[i].x[2]){v[i]=v.back();v.pop_back();ch=true;--i;}
   for(int i=0;i<int(v.size())&&!ch;++i)for(int j=0;j<i&&!ch;++j)for(int k=0;k<3;++k)
    if(v[i].x[(k+1)%3]==v[j].x[(k+1)%3]&&v[i].x[(k+2)%3]==v[j].x[(k+2)%3]){
      v[j].x[k]^=v[i].x[k];v[i]=v.back();v.pop_back();ch=true;break;}
 }
}
int flipcount(const std::vector<T>&v){int z=0;for(int i=0;i<int(v.size());++i)for(int j=0;j<i;++j)for(int k=0;k<3;++k)z+=v[i].x[k]==v[j].x[k];return z;}
struct Mat{std::array<U,12>w{}; U lo=0,hi=0;};
bool compress(std::vector<T>&v,int k){
 const int d[]={12,48,16}; const int p=(k+1)%3,q=(k+2)%3,nd=d[p]*d[q],nb=(nd+63)/64;std::array<Mat,768> P{};
 for(int i=0;i<int(v.size());++i){
  Mat z{};if(i<64)z.lo=U(1)<<i;else z.hi=U(1)<<(i-64);
  for(U x=v[i].x[p];x;x&=x-1){int u=__builtin_ctzll(x);for(U y=v[i].x[q];y;y&=y-1){int h=u*d[q]+__builtin_ctzll(y);z.w[h>>6]^=U(1)<<(h&63);}}
  int top=-1;
  for(;;){
   for(int g=nb-1;g>=0;--g)if(z.w[g]){top=g*64+lz(z.w[g]);break;}
   if(top<0){
    U a=v[i].x[k];for(int j=0;j<i;++j)if((j<64?z.lo>>j:z.hi>>(j-64))&1)v[j].x[k]^=a;
    v[i]=v.back();v.pop_back();clean(v);return true;}
   if(!P[top].w[top>>6]){P[top]=z;break;}
   for(int g=0;g<=(top>>6);++g)z.w[g]^=P[top].w[g];z.lo^=P[top].lo;z.hi^=P[top].hi;top=-1;
  }
 }
 return false;
}
bool ok(const std::vector<T>&v){
 bool x[12][48][16]={};
 for(auto &t:v)for(int i=0;i<12;++i)if(t.x[0]>>i&1)for(int j=0;j<48;++j)if(t.x[1]>>j&1)for(int k=0;k<16;++k)if(t.x[2]>>k&1)x[i][j][k]^=1;
 for(int i=0;i<12;++i)for(int j=0;j<48;++j)for(int k=0;k<16;++k)
  if(x[i][j][k]!=((i%6==j/8)&&(j%8==k/2)&&(k%2==i/6)))return false;
 return true;
}
int main(int argc,char**argv){
 assert(argc>=7);std::ifstream fs(argv[1]);int n;fs>>n;std::vector<std::vector<T>> seed;
 for(int s=0;s<n;++s){int d;fs>>d;std::vector<T>v(d);for(auto&t:v)for(auto &u:t.x)fs>>u;assert(ok(v));seed.push_back(v);}
 int cap=atoi(argv[2]),len=atoi(argv[3]),minr=74;long long N=atoll(argv[4]);gen.seed(atoll(argv[5]));std::vector<T>v=seed[0];
 long long nn[128]={}, kk[128]={}, plus=0,flip=0,red=0;
 for(long long z=0;z<N;++z){
  int r=v.size(),i,j,k;std::vector<std::array<int,3>> f;
  if(r<minr){
   assert(ok(v));minr=r;std::cerr<<"found "<<z<<" r="<<r<<" flip "<<flip<<" plus "<<plus<<" red "<<red<<"\n";
   std::ofstream out(std::string(argv[6])+"-"+std::to_string(minr)+".txt");out<<r<<"\n";for(auto&t:v)out<<t.x[0]<<" "<<t.x[1]<<" "<<t.x[2]<<"\n";if(r<=72)break;}
  ++nn[r];
  if(z%len==0){v=seed[ri(seed.size())];r=v.size();}
  if(z%25==0){
   int start=ri(3);bool d=false;for(int h=0;h<3&&!d;++h)d=compress(v,(h+start)%3);
   if(d){++red;continue;}}
  for(i=0;i<r;++i)for(j=0;j<i;++j)for(k=0;k<3;++k)if(v[i].x[k]==v[j].x[k])f.push_back({i,j,k});
  if(r<cap&&(f.empty()||ri(8)==0)){
   i=ri(r);j=ri(r-1);if(j>=i)++j;k=ri(3);T w=v[i];w.x[k]=v[j].x[k];v[i].x[k]^=w.x[k];v.push_back(w);int a=r,b=j;if(ri(2))std::swap(a,b);int kk=(k+1+ri(2))%3;int ll=3-k-kk;v[a].x[kk]^=v[b].x[kk];v[b].x[ll]^=v[a].x[ll];++plus;clean(v);
  }else if(!f.empty()){
   auto m=f[ri(f.size())];i=m[0];j=m[1];k=m[2];if(ri(2))std::swap(i,j);if(ri(2)){v[i].x[(k+1)%3]^=v[j].x[(k+1)%3];v[j].x[(k+2)%3]^=v[i].x[(k+2)%3];}
   else{v[i].x[(k+2)%3]^=v[j].x[(k+2)%3];v[j].x[(k+1)%3]^=v[i].x[(k+1)%3];}++flip;clean(v);
  }else{v=seed[ri(seed.size())];}
  if(z%100000==0){std::cerr<<"step "<<z<<" min "<<minr<<" flip "<<flip<<" plus "<<plus<<" red "<<red<<" visits";for(int k=minr;k<=cap;++k)std::cerr<<" "<<nn[k];std::cerr<<"\n";}
 }
 assert(ok(v));std::cerr<<"complete minimum "<<minr<<" visits";for(int k=minr;k<=cap;++k)std::cerr<<" "<<nn[k];std::cerr<<"\n";
}
