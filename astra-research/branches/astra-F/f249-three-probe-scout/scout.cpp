#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
struct RNG {
 uint64_t s;
 uint64_t next(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
 uint32_t mod(uint32_t n){return next()%n;}
};
int gm(int x,int y){int r=0;while(y){if(y&1)r^=x;y>>=1;x<<=1;if(x&8)x^=11;}return r;}
int gi(int x){for(int y=1;y<8;y++) if(gm(x,y)==1)return y;abort();}
struct Mat{ array<uint32_t,32> row{}; };
int N;
int par(uint32_t x){return __builtin_parity(x);}
void upd(Mat &B,uint32_t x,uint32_t y){while(x){int i=__builtin_ctz(x);x&=x-1;B.row[i]^=y;}}
struct Info{
 int r=0; array<int,32> piv{}; array<uint32_t,32> V{}, U{}, E{};
 void load(const Mat &A){
  r=0;V=A.row;E.fill(0);U.fill(0);piv.fill(0);
  for(int i=0;i<N;i++)E[i]=1u<<i;
  for(int j=0;j<N;j++){
   int i=r;while(i<N && !(V[i]>>j&1))i++;
   if(i==N)continue;
   swap(V[i],V[r]);swap(E[i],E[r]);piv[r]=j;
   for(i=0;i<N;i++)if(i!=r && (V[i]>>j&1)){V[i]^=V[r];E[i]^=E[r];}
   r++;
  }
  for(int j=0;j<r;j++)for(int i=0;i<N;i++)if(A.row[i]>>piv[j]&1)U[j]|=1u<<i;
 }
 int delta(uint32_t x,uint32_t y) const{
  uint32_t z=0,w=0,yy=0;bool outside=false;
  for(int j=0;j<r;j++)if(y>>piv[j]&1){z|=1u<<j;yy^=V[j];}
  for(int j=r;j<N;j++)if(par(E[j]&x)){outside=true;break;}
  if(outside)return (yy!=y);
  if(yy!=y)return 0;
  while(z){int j=__builtin_ctz(z);z&=z-1;w^=E[j];}
  return -par(w&x);
 }
 bool sample(RNG& rng,uint32_t &x,uint32_t &y) const{
  if(r==0)return false;
  uint32_t v=1+rng.mod((1u<<r)-1);
  uint32_t z=rng.mod(1u<<r);
  if(!par(v&z))z^=v&(-v);
  x=y=0;
  while(v){int i=__builtin_ctz(v);v&=v-1;x^=U[i];}
  while(z){int i=__builtin_ctz(z);z&=z-1;y^=V[i];}
  return true;
 }
};
using Tape=array<Mat,8>;
array<int,16> deps{};
int nd=0;
Tape base(RNG&rng,int m){
 Tape z;
 const int x[6]={1,2,4,3,5,6};
 const int c[6]={7,5,1,2,4,3};
 for(int lane=0;lane<m;lane++){
  int a=1+rng.mod(7);
  for(int j=0;j<6;j++){
   int v=0;
   for(int t=0;t<3;t++) if(par(gm(gi(a),1<<t)&x[j]))v|=1<<t;
   upd(z[gm(a,c[j])],v<<(3*lane),x[j]<<(3*lane));
  }
 }
 return z;
}
bool verify(const Tape&T,int m){
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
   int ans=0;for(int a=1;a<8;a++)if(T[a].row[i]>>j&1)ans^=a;
   if(ans!=(i/3==j/3?gm(1<<(i%3),1<<(j%3)):0))return false;
 }
 return true;
}
void save(const Tape &T,int rank,int m,uint64_t cycles){
 assert(verify(T,m));
 string name="scout_m"+to_string(m)+"_best.json";
 ofstream out(name);
 out<<"{\"rank\":"<<rank<<",\"lanes\":"<<m<<",\"cycles\":"<<cycles<<",\"banks\":[";
 for(int a=1;a<8;a++){if(a!=1)out<<",";out<<"[";for(int i=0;i<N;i++){if(i)out<<",";out<<T[a].row[i];}out<<"]";}
 out<<"]}\n";
}
struct Move{int mask=0;uint32_t x=0,y=0;};
int main(int argc,char**argv){
 int m=argc>1?atoi(argv[1]):5;
 uint64_t seed=argc>2?strtoull(argv[2],nullptr,10):17171;
 uint64_t budget=argc>3?strtoull(argv[3],nullptr,10):100000;
 int B=argc>4?atoi(argv[4]):256;
 N=3*m;assert(N<=24 && seed);
 RNG rng{seed};
 for(int k=1;k<128;k++){
  int t=0;for(int i=0;i<7;i++)if(k>>i&1)t^=i+1;
  if(!t)deps[nd++]=k;
 }
 assert(nd==15);
 Tape T;array<Info,8> I;
 int best=6*m,cur=6*m;
 int goal=(63*m+10)/11+(m%11==4);
 uint64_t restarts=0,steps=0,evals=0,noprogress=0;
 Move last;
 auto restart=[&](){T=base(rng,m);cur=6*m;last={};restarts++;noprogress=0;for(int a=1;a<8;a++)I[a].load(T[a]);assert(verify(T,m));};
 restart();
 while(steps<budget){
  steps++;noprogress++;
  int bestd=99;Move cand;int ties=0;
  int phase=(steps%5000)/1000;
  int limit=(phase>=3?2:1);
  for(int k=0;k<B;k++){
   int dep=deps[rng.mod(nd)];
   if(k%2 && __builtin_popcount(dep)!=3) dep=deps[k%nd];
   int v = rng.mod(__builtin_popcount(dep));
   int h=dep;while(v--)h&=h-1;
   int a=__builtin_ctz(h)+1;
   uint32_t x,y;
   if(!I[a].sample(rng,x,y))continue;
   if(dep==last.mask && x==last.x && y==last.y)continue;
   int d=-1;h=dep&~(1<<(a-1));
   while(h){int i=__builtin_ctz(h)+1;h&=h-1;d+=I[i].delta(x,y);}
   evals++;
   if(cur+d>6*m+limit)continue;
   if(d<bestd){bestd=d;cand={dep,x,y};ties=1;}
   else if(d==bestd&&rng.mod(++ties)==0)cand={dep,x,y};
   if(d<=-2||cur+d<best)break;
  }
  if(bestd==99 || noprogress>4000+rng.mod(3000)){restart();continue;}
  if(bestd>0 && rng.mod(100)>(phase==4?85:55))continue;
  if(bestd<=0 && phase>=2 && cur<6*m+limit && rng.mod(100)==0){
   // Escape plateau by injecting a random kernel-aligned rank-one move.
   int dep=deps[rng.mod(nd)];
   uint32_t x=1+rng.mod((1u<<N)-1),y=1+rng.mod((1u<<N)-1);int d=0;
   for(int a=1;a<8;a++)if(dep>>(a-1)&1)d+=I[a].delta(x,y);
   if(cur+d<=6*m+limit){cand={dep,x,y};bestd=d;}
  }
  for(int a=1;a<8;a++)if(cand.mask>>(a-1)&1){upd(T[a],cand.x,cand.y);I[a].load(T[a]);}
  cur+=bestd;last=cand;
  int sr=0;for(int a=1;a<8;a++)sr+=I[a].r;assert(sr==cur);
  if(cur<best){best=cur;noprogress=0;save(T,best,m,steps);printf("IMPROVEMENT rank=%d m=%d step=%llu evals=%llu\n",best,m,(unsigned long long)steps,(unsigned long long)evals);fflush(stdout);if(best==goal)break; }
  if(steps%50000==0){printf("progress m=%d step=%llu best=%d cur=%d restarts=%llu\n",m,(unsigned long long)steps,best,cur,(unsigned long long)restarts);fflush(stdout);}
 }
 assert(verify(T,m));
 printf("DONE m=%d best=%d lower=%d steps=%llu evals=%llu restarts=%llu\n",m,best,goal,(unsigned long long)steps,(unsigned long long)evals,(unsigned long long)restarts);
}
