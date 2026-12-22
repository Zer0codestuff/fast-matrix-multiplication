#include <iostream>
#include <vector>
#include <random>
#include <cstdint>
#include <cstdlib>
using namespace std;
int main(int argc,char**argv){
 int k=atoi(argv[1]),d=atoi(argv[2]),p=atoi(argv[3]),seed=argc>4?atoi(argv[4]):738;
 vector<int> ps,qs,pidx(1<<d,-1),qidx(1<<d,-1);
 for(int x=0;x<(1<<d);++x){
   if(__builtin_popcount((unsigned)x)==p){pidx[x]=ps.size(); ps.push_back(x);}
   if(__builtin_popcount((unsigned)x)==p+1){qidx[x]=qs.size(); qs.push_back(x);}
 }
 int m=ps.size()*k,n=qs.size()*k,lim=(m+63)/64;
 vector<uint64_t> H((size_t)n*lim);
 mt19937 gen(seed);
 for(int i=0;i<k;++i)for(int j=0;j<k;++j){
   unsigned v=gen()&((1<<d)-1);
   for(int a=0;a<(int)ps.size();++a){
     unsigned x=ps[a],avail=v&~x;
     int c=j*ps.size()+a;
     while(avail){
       unsigned bit=avail&(-avail);avail^=bit;
       int r=i*qs.size()+qidx[x|bit];
       H[(size_t)r*lim+c/64]^=1ULL<<(c%64);
     }
   }
 }
 vector<int> piv(m,-1);int rank=0;
 for(int i=0;i<n;++i){
   auto row=&H[(size_t)i*lim];
   for(int q=0;q<lim;++q){
     while(row[q]){
       int c=q*64+__builtin_ctzll(row[q]);int j=piv[c];
       if(j<0){piv[c]=i;++rank;goto declared;}
       const auto prev=&H[(size_t)j*lim];
       for(int a=q;a<lim;++a)row[a]^=prev[a];
     }
   }
   declared:;
 }
 int delta=ps.size()*(d-p)/d;
 cout<<"k="<<k<<" d="<<d<<" p="<<p<<" seed="<<seed<<" n="<<n<<" m="<<m<<" rank="<<rank<<" delta="<<delta<<" ratio="<<(double)rank/delta<<" baseline="<<2*k-1<<"\n";
}
