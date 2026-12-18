#include <array>
#include <algorithm>
#include <cstdio>
#include <vector>
using namespace std;
using Rows = array<unsigned,7>;
const int NMAX=7;
static void rows(int n,unsigned s,Rows& R, Rows& L) {
  R.fill(0);L.fill(0);int p=0;
  for(int i=0;i<n;++i) for(int j=i+1;j<n;++j,++p) {
    int a=i,b=j;
    if((s>>p)&1) swap(a,b);
    R[a]|=1u<<b;L[b]|=1u<<a;
  }
}
static unsigned relabel(int n,const Rows& R,const array<int,NMAX>& p) {
  int t=0;unsigned u=0;
  for(int i=0;i<n;++i) for(int j=i+1;j<n;++j,++t)u|=((R[p[j]]>>p[i])&1u)<<t;
  return u;
}
int main() {
  puts("[");
  for(int n=3;n<=6;++n) {
    unsigned lim=1u<<(n*(n-1)/2);
    vector<unsigned char> seen(lim);
    vector<Rows> incols(lim);
    Rows R,L;
    for(unsigned b=0;b<lim;++b)rows(n,b,R,incols[b]);
    int best=0,reps=0,total=0;unsigned mxA=0,mxB=0,mxC=0;
    for(unsigned a=0;a<lim;++a)if(!seen[a]) {
      ++reps; rows(n,a,R,L);
      array<int,NMAX> p={0,1,2,3,4,5,6};
      do {seen[relabel(n,R,p)]=true;} while(next_permutation(p.begin(),p.begin()+n));
      for(unsigned b=0;b<lim;++b) {
        total++;
        const Rows& in=incols[b];
        int score=0,t=0;unsigned c=0;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j,++t) {
          int plus=__builtin_popcount(R[i]&in[j]);
          int minus=__builtin_popcount(R[j]&in[i]);
          if(plus>minus){c|=1u<<t;score+=plus;}else score+=minus;
        }
        if(score>best){best=score;mxA=a;mxB=b;mxC=c;}
      }
    }
    printf("  {\"vertices\":%d,\"representatives_A\":%d,\"A_B_pairs\":%d,\"unique_upper\":%d,\"witness\":[%u,%u,%u]}%s\n",n,reps,total,best,mxA,mxB,mxC,n<6?",":"");
  }
  puts("]");
}
