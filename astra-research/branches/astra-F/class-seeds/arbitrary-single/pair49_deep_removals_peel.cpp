#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
using U=uint64_t;
std::array<std::array<unsigned,3>,49>D{};
std::array<std::array<unsigned,16>,3> pivot{};
unsigned rank0[3],k,lim,n,spec[16];
U avoid=0,cnt[17][17][17]{},left[17][17][17]{},byblock[17]{},choose[50][17]{},nt=0;
bool print_mask=false;
struct DSU{
 unsigned P[16]={};
 DSU(){for(unsigned i=0;i<16;i++)P[i]=i;}
 unsigned f(unsigned i){while(i!=P[i]){P[i]=P[P[i]];i=P[i];}return i;}
 void join(unsigned a,unsigned b){P[f(a)]=f(b);}
};
unsigned matroid(unsigned mode,unsigned *groups,unsigned mask){
 unsigned pivot[16]={},track[16]={};DSU f;
 while(mask){
  unsigned j=__builtin_ctz(mask);mask^=1u<<j;
  unsigned v=D[spec[j]][mode],s=1u<<j;
  while(v){
   unsigned h=31-__builtin_clz(v);
   if(pivot[h]){v^=pivot[h];s^=track[h];}
   else{pivot[h]=v;track[h]=s;break;}
  }
  if(!v)while(s){unsigned h=__builtin_ctz(s);s^=1u<<h;f.join(h,j);}
 }
 for(unsigned i=0;i<k;i++)groups[f.f(i)]|=1u<<i;
 unsigned coloop=0;
 for(unsigned i=0;i<k;i++)if(groups[i] && !(groups[i]&(groups[i]-1)))coloop|=groups[i];
 return coloop;
}
unsigned rank_mode(unsigned m,unsigned mask){
 unsigned P[16]={},n=0;
 while(mask){
  unsigned j=__builtin_ctz(mask);mask^=1u<<j;unsigned v=D[spec[j]][m];
  while(v){
   unsigned b=31-__builtin_clz(v);if(P[b])v^=P[b];else{P[b]=v;++n;break;}
  }
 }
 return n;
}
unsigned peel(){
 unsigned G[3][16]={},c[3],all=(1u<<k)-1;
 for(unsigned a=0;a<3;a++)c[a]=matroid(a,G[a],all);
 for(unsigned a=0;a<3;a++)if(c[a])for(unsigned b=0;b<3;b++)if(b!=a)
  for(unsigned j=0;j<k;j++){
   unsigned x=G[b][j];if(!x||(x&~c[a]))continue;
   unsigned s=__builtin_popcount(x);
   if(rank_mode(a,all^x)+s!=rank0[a]||rank_mode(b,x)+rank_mode(b,all^x)!=rank0[b])std::abort();
   return s;
  }
 return 0;
}
void emit(U mask){
 ++nt;++cnt[rank0[0]][rank0[1]][rank0[2]];
 unsigned t=peel();
 if(t){++byblock[t];return;}
 ++left[rank0[0]][rank0[1]][rank0[2]];
 if(print_mask)std::cout << mask << " "<<rank0[0]<<" "<<rank0[1]<<" "<<rank0[2]<<"\n";
}
void go(unsigned j,unsigned lo,U mask){
 if(j==k){emit(mask);return;}
 for(unsigned i=lo;i+k-j<=n;i++){
  spec[j]=i;
  int p[3];
  for(unsigned m=0;m<3;m++){
   unsigned x=D[i][m];p[m]=-1;
   while(x){
    int q=31-__builtin_clz(x);if(!pivot[m][q]){p[m]=q;pivot[m][q]=x;++rank0[m];break;}x^=pivot[m][q];
   }
  }
  if(rank0[0]<=lim && rank0[1]<=lim && rank0[2]<=lim)go(j+1,i+1,mask|(U(1)<<i));
  else avoid+=choose[n-i-1][k-j-1];
  for(unsigned m=0;m<3;m++)if(p[m]>=0){pivot[m][p[m]]=0;--rank0[m];}
 }
}
int main(int argc,char**argv){
 if(argc<3)return 1;k=std::stoul(argv[1]);lim=std::stoul(argv[2]);print_mask=argc>=4;
 std::cin>>n;if(n!=49||k>16||lim>16)return 2;
 for(unsigned i=0;i<n;i++)for(unsigned m=0;m<3;m++)std::cin>>D[i][m];
 for(unsigned i=0;i<=n;i++){choose[i][0]=1;for(unsigned j=1;j<=k;j++)if(j<=i)choose[i][j]=(i?choose[i-1][j-1]+choose[i-1][j]:0);}
 const bool given=argc>=5 && !std::strcmp(argv[4],"given");
 if(given){
  U mask;unsigned a,b,c;
  while(std::cin>>mask>>a>>b>>c){
   unsigned q=0;U w=mask;while(w){unsigned j=__builtin_ctzll(w);w^=U(1)<<j;if(q>=k||j>=n)return 6;spec[q++]=j;}
   if(q!=k)return 7;unsigned all=(1u<<k)-1;
   for(unsigned m=0;m<3;m++)rank0[m]=rank_mode(m,all);
   if(rank0[0]!=a||rank0[1]!=b||rank0[2]!=c)return 8;
   emit(mask);
  }
 }else go(0,0,0);
 U sum=avoid,leftsum=0,peeled=0;
 for(unsigned i=0;i<=lim;i++)for(unsigned j=0;j<=lim;j++)for(unsigned l=0;l<=lim;l++)if(cnt[i][j][l]){
  std::cerr << "shape "<<i<<" "<<j<<" "<<l<<" deep "<<cnt[i][j][l]<<" remaining "<<left[i][j][l]<<"\n";
  sum+=cnt[i][j][l];leftsum+=left[i][j][l];
 }
 for(unsigned k0=1;k0<=k;k0++)if(byblock[k0]){
  std::cerr<<"peeled block "<<k0<<" count "<<byblock[k0]<<"\n";peeled+=byblock[k0];
 }
 if((!given&&sum!=choose[n][k])||leftsum+peeled!=nt)return 3;
 std::cerr<<"pruned "<<avoid<<" still deep "<<nt<<" peeled "<<peeled<<" remaining "<<leftsum<<" total "<<sum<<"\n";
}
