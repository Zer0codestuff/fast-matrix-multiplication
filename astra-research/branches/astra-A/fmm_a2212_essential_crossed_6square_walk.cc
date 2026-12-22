#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
#include <tuple>
using namespace std;
using A=array<uint32_t,3>;using S=vector<A>;
struct X{
 array<uint64_t,8>v{};
 int top()const{for(int j=7;j>=0;j--)if(v[j])return 64*j+63-__builtin_clzll(v[j]);return -1;}
 X operator^(const X&b)const{X z;for(int j=0;j<8;j++)z.v[j]=v[j]^b.v[j];return z;}
};
struct Job{array<int,3>d;S initial;int target;};
X dyad(uint32_t a,uint32_t b,int k){
 X x;for(;a;a&=a-1){
  int i=k*__builtin_ctz(a),w=i&63;x.v[i>>6]|=uint64_t(b)<<w;
  if(w+k>64)x.v[(i>>6)+1]|=uint64_t(b)>>(64-w);
 }return x;
}
void remove_zero(S&s){s.erase(remove_if(s.begin(),s.end(),[](A a){return !(a[0]&&a[1]&&a[2]);}),s.end());}
S compress(const S&s,int h,const array<int,3>&d){
 assert(s.size()<32);
 int a=(h+1)%3,b=(h+2)%3,k=d[b];
 array<X,512>P{};array<uint32_t,512>C{};S T;
 for(auto u:s){
  X z=dyad(u[a],u[b],k);uint32_t t=0;
  bool keep=false;
  for(int j=z.top();j>=0;j=z.top()){
   if(P[j].top()<0){P[j]=z;C[j]=t^(1U<<T.size());T.push_back(u);keep=true;break;}
   z=z^P[j];t^=C[j];
  }
  if(!keep)for(;t;t&=t-1)T[__builtin_ctz(t)][h]^=u[h];
 }
 remove_zero(T);return T;
}
void reduce(S&s,const array<int,3>&d,int start){
 remove_zero(s);
 while(true){
  S t=s;
  for(int i=0;i<3;i++){S v=compress(s,(start+i)%3,d);if(v.size()<t.size())t=move(v);}
  if(t.size()==s.size())break;
  s=move(t);
 }
 sort(s.begin(),s.end());
}
uint64_t sig(const S&s){
 uint64_t h=0x9E3779B97F4A7C15ULL;
 for(A a:s){
  uint64_t x=uint64_t(a[0])|(uint64_t(a[1])<<20)|(uint64_t(a[2])<<40);
  x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL;
  x=(x^(x>>27))*0x94D049BB133111EBULL;
  h^=(x^(x>>31))+ (h<<6)+(h>>2);
 }
 return h;
}
void flip(S&s,int i,int j,int h,int z){
 int a=(h+1+z)%3,b=(h+2-z)%3;
 s[i][a]^=s[j][a];s[j][b]^=s[i][b];
}
vector<array<int,3>> choices(const S&s){
 vector<array<int,3>> M;
 for(int i=0;i<(int)s.size();i++)for(int j=0;j<i;j++)
  for(int h=0;h<3;h++)if(s[i][h]==s[j][h])M.push_back({i,j,h});
 return M;
}

struct Metric{int support,weight,raw, b_rank, dep;};
unsigned pa(unsigned a){return (a>>4&1)|(((a>>6^a>>7)&1)<<1)|((a>>8&1)<<2)|((a>>11&1)<<3);}
unsigned pc(unsigned a){return (a&15)|((a>>11&1)<<4);}
unsigned bflat(unsigned a,unsigned b){unsigned z=0;for(;a;a&=a-1)z|=b<<(5*__builtin_ctz(a));return z;}
int qr(unsigned x){
 unsigned D[5]={};int n=0;
 for(int k=0;k<4;++k){unsigned v=(x>>(5*k))&31;while(v){unsigned i=__builtin_ctz(v);
 if(!D[i]){D[i]=v;++n;break;}v^=D[i];}}
 return n;
}
Metric metric(const S&s){
 unsigned H[32]={},B[32]={},D[10]={};int n=0,r=0,w=0,k0=0,br=0;
 for(auto a:s){unsigned p=pa(a[0]),q=pc(a[2]);if(!p||!q)continue;++r;
   int j=0;while(j<n&&B[j]!=a[1])++j;if(j==n)B[n++]=a[1];H[j]^=bflat(p,q);
 }
 for(int i=0;i<n;++i)if(H[i]){w+=qr(H[i]);++k0;unsigned v=B[i];while(v){unsigned j=__builtin_ctz(v);if(!D[j]){D[j]=v;++br;break;}v^=D[j];}}
 return {k0,w,r,br,k0-br};
}
int score(const Metric&x,int r){return x.weight*190+x.support*13+x.dep*6+x.raw*17-(r-17)*45;}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int seconds=atoi(argv[2]),extra=atoi(argv[3]);unsigned seed=strtoul(argv[4],nullptr,10);
 ifstream in(argv[1]);int J;in>>J;vector<Job> jobs(J);
 for(auto &p:jobs){int n;in>>n>>p.d[0]>>p.d[1]>>p.d[2]>>p.target;p.initial.resize(n);for(A&a:p.initial)in>>a[0]>>a[1]>>a[2];}
 constexpr int lim=24;vector<S> pool[lim][16];int best[lim]={};
 uint64_t count=0,visit=0,redo=0,exceeded=0;
 mt19937 G(seed);
 auto t0=chrono::steady_clock::now();auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 const int m=17+extra;const array<int,3>d={12,10,12};
 vector<S>base0;for(auto&j:jobs)base0.push_back(j.initial);
 for(int rep=0;elapsed()<seconds;++rep){
  S s=base0[G()%base0.size()];int h0=G()%6;
  if(rep%4!=0){for(int i=0;i<30;++i){int u=17+G()%(m-16),v=G()%16;const auto&L=pool[u][v];if(L.empty())continue;s=L[G()%L.size()];break;}}
  unordered_set<uint64_t>M;
  auto ms=metric(s);
  for(int q=0;q<170;q++){
   auto f=choices(s);S win;Metric mw{};int val=-1000000,TR=1+G()%4;
   if(rep%4==0)TR=1;
   for(int a=0;a<TR;++a){
    ++count;S u=s;bool grow=f.empty()||(s.size()<m&&G()%5==0);
    if(grow && s.size()>=m)continue;
    if(grow){int i=G()%s.size(),k=G()%s.size(),h=G()%3;if(i==k||s[i][h]==s[k][h])continue;
       A c=s[i];u[i][h]^=s[k][h];c[h]=s[k][h];u.push_back(c);flip(u,u.size()-1,k,h,G()%2);
    }else{auto z=f[G()%f.size()];flip(u,z[0],z[1],z[2],G()%2);}
    reduce(u,d,G()%3);int r=u.size();if(r>m)continue;
    uint64_t sig0=sig(u);
    if(!M.insert(sig0).second)continue;
    ++visit;
    if(r<17){cout<<"CANDIDATE "<<r<<"\n";for(A a:u)cout<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";return 0;}
    auto mu=metric(u);
    int val0=score(mu,r)+int(G()%100u);
    if(h0==1)val0+=mu.raw*40;
    if(h0==2)val0+=mu.dep*70;
    if(h0==3)val0-=mu.raw*13;
    if(h0==4)val0+=mu.b_rank*25;
    if(h0==5)val0-=mu.weight*200;
    if(val0>val){val=val0;win=move(u);mw=mu;}
   }
   if(win.empty())continue;
   int r=win.size();const int value=score(mw,r);
   if(value>best[r]){
      best[r]=value;
      cout<<"BEST "<<r<<" "<<mw.raw<<" "<<mw.support<<" "<<mw.weight<<" "<<mw.b_rank<<" "<<mw.dep<<" "<<elapsed()<<"\n";
      for(auto a:win)cout<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";cout<<flush;
   }
   int cat=min(15,mw.weight);auto&V=pool[r][cat];if(V.size()<64)V.push_back(win);else if(G()%3==0)V[G()%V.size()]=win;
   if((r<(int)s.size())||score(mw,r)>=score(ms,s.size())||G()%12==0||rep%6==4){s=move(win);ms=mw;}
  }
  ++redo;if(rep%1800==0)cout<<"COUNTS "<<count<<" "<<visit<<" "<<redo<<" "<<elapsed()<<"\n"<<flush;
 }
 cout<<"END "<<count<<" "<<visit<<" "<<redo<<" "<<elapsed()<<"\n";
}
