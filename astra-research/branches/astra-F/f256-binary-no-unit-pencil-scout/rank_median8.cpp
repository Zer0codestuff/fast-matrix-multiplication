#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M=uint64_t;
int R(M X){
 unsigned char B[8];int r=0;
 for(int i=0;i<8;i++)B[i]=X>>(8*i);
 for(int j=0;j<8;j++){
  int i=r;while(i<8&&!(B[i]>>j&1))i++;
  if(i==8)continue;
  auto t=B[i];B[i]=B[r];B[r]=t;
  for(i=r+1;i<8;i++)if(B[i]>>j&1)B[i]^=B[r];
  r++;
 }
 return r;
}
M tr(M A){M B=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(A>>(8*i+j)&1)B|=M(1)<<(8*j+i);return B;}
vector<int> basis(const vector<int>& A){
 int B[8]={};
 vector<int> out;
 for(int a:A){int w=a;while(w){int j=31-__builtin_clz(w);if(!B[j]){B[j]=w;out.push_back(a);break;}w^=B[j];}}
 return out;
}
vector<int> sp(const vector<int>& A){vector<int>S={0};for(int a:A){int k=S.size();for(int i=0;i<k;i++)S.push_back(a^S[i]);}return S;}
vector<int> cols(M A){A=tr(A);vector<int>C;for(int j=0;j<8;j++)C.push_back(int(A>>(8*j))&255);return basis(C);}
vector<int> inter(M A,M B){
 auto X=sp(cols(A)),Y=sp(cols(B));bool set[256]={};for(auto t:Y)set[t]=true;
 vector<int>C;for(int t:X)if(set[t])C.push_back(t);return basis(C);
}
M dyad(int a,int b){M out=0;for(int i=0;i<8;i++)if(a>>i&1)out|=M(b)<<(8*i);return out;}
int main(){
 M A=0,B=0;
 // finite 0 long twice, finite 1 long once, and infinity long once.
 for(int i=0;i<6;i++)A|=M(1)<<(9*i);
 for(int j=0;j<3;j++)B|=M(1)<<(8*(2*j+1)+2*j);
 B|=M(1)<<(9*4);B|=M(1)<<(9*5);
 B|=M(1)<<(9*6);B|=M(1)<<(9*7);
 A|=M(1)<<(8*7+6);
 int ra=R(A),rb=R(B),rc=R(A^B),g=(ra+rb-rc)/2;
 assert(ra==7&&rb==6&&rc==7&&g==3);
 auto U=inter(A,B),V=inter(tr(A),tr(B));
 vector<M> F;
 for(int a:U)for(int b:V)F.push_back(dyad(a,b));
 assert(F.size()==25);
 M Z=0;
 uint64_t passed=0;
 for(uint64_t j=1;j<(1ULL<<F.size());j++){
  int k=__builtin_ctzll(j);
  Z^=F[k];
  if(R(Z)!=g || R(A^Z)!=ra-g || R(B^Z)!=rb-g) continue;
  if(!passed)printf("FIRST Z=%016llx A=%016llx B=%016llx\n",(unsigned long long)Z,(unsigned long long)A,(unsigned long long)B);
  passed++;
 }
 printf("A rank=%d B rank=%d C rank=%d wanted=%d candidates=%llu length10_medians=%llu\n",ra,rb,rc,g,(unsigned long long)(1ULL<<F.size()),(unsigned long long)passed);
}
