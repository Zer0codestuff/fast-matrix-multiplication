#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=23, D=9, mod=65521;
int seedv[N][D],invv[mod],rotv[N],first=0,last=0;
array<array<int,D>,D> E{};
vector<uint8_t> states(1u<<N, 0), ranks(1u<<N,0);
long long allseen[11]{}; long long stage[5]{};
uint32_t rot(uint32_t s) {
 uint32_t t=0;
 while(s){unsigned l=__builtin_ctz(s);s&=s-1;t|=1u<<rotv[l];}
 return t;
}
void dfs(int i,int r,int k,uint32_t mask){
 if(k>=first){ranks[mask]=r;states[mask]=1;allseen[k]++;}
 if(k==last)return;
 for(int j=i;j<N;j++){
  array<int,D> v={};
  for(int q=0;q<D;q++)v[q]=seedv[j][q];
  int pv=-1;
  for(int q=0;q<D;q++){
   if(!v[q]) continue;
   if(!E[q][q]) {pv=q;break;}
   long long u=v[q];
   for(int t=q;t<D;t++){
     int z=(v[t]-u*E[q][t])%mod;
     v[t]=z<0?z+mod:z;
   }
  }
  if(pv>=0){
   long long u=invv[v[pv]];
   for(int q=pv;q<D;q++)E[pv][q]=u*v[q]%mod;
  }
  dfs(j+1,r+(pv>=0),k+1,mask+(1u<<j));
  if(pv>=0)E[pv].fill(0);
 }
}
int main(int argc,char **argv){
 first=atoi(argv[1]);last=atoi(argv[2]);
 if(first<1||last>10||first>last)return 2;
 invv[1]=1;for(int i=2;i<mod;i++)invv[i]=mod-((long long)(mod/i)*invv[mod%i]%mod);
 for(int i=0;i<N;i++){
  cin>>rotv[i];
  for(int j=0;j<D;j++){cin>>seedv[i][j];seedv[i][j]=(seedv[i][j]%mod+mod)%mod;}
 }
 dfs(0,0,0,0);
 for(uint32_t mask=1;mask<(1u<<N);mask++){
  if(!states[mask]||__builtin_popcount(mask)!=10)continue;
  auto a=rot(mask),b=rot(a);
  if(mask>a||mask>b) continue;
  stage[0]++;
  int k=__builtin_popcount(mask);
  if(ranks[mask]==k||ranks[a]==k||ranks[b]==k)continue;
  if(__builtin_popcount(mask & ((1u<<11)-1))<2||__builtin_popcount(mask >> 11)<2){stage[1]++;continue;}
  bool solved=false;
  for(uint32_t s=mask;s;s&=s-1){
    const uint32_t t=mask^(1u<<__builtin_ctz(s)),u=rot(t),v=rot(u);
    int d0=ranks[mask]-ranks[t],d1=ranks[a]-ranks[u],d2=ranks[b]-ranks[v];
    if(d0+d1+d2>=2){solved=true;break;}
  }
  if(solved){stage[2]++;continue;}
  stage[3]++;
  cout<<k<<" "<<mask<<" "<<(int)ranks[mask]<<" "<<(int)ranks[a]<<" "<<(int)ranks[b]<<"\n";
 }
 for(int i=first;i<=last;i++)cerr<<i<<" "<<allseen[i]<<"\n";
 for(int i=0;i<4;i++)cerr<<"stage "<<i<<" "<<stage[i]<<"\n";
}
