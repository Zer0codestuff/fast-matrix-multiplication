#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using U=unsigned;
using Q=uint64_t;
struct Lin{
 std::array<Q,48> f{};
 U r=0;
 bool add(Q x){
  while(x){int i=63-std::countl_zero(x);if(!f[i]){f[i]=x;r++;return true;}x^=f[i];}
  return false;
 }
};
Q m2(U x,U y,U d){Q s=0;for(;x;x&=x-1)s|=Q(y)<<(d*std::countr_zero(x));return s;}
Q m3(U x,U y,U z){return m2(m2(x,y,4),z,4);}
std::array<U,10> A{},B{},C{},ra{};
std::array<std::array<Q,16>,8> AB{};
bool dump=false;
Q nodes=0,leaves=0,full=0,right=0,right2=0,circuits=0,ob=0;
void leaf(){
 leaves++;
 U n=0;std::array<U,4> rel{};
 std::array<U,12> m{},pre{};
 for(U i=0;i<10;i++){
  U x=AB[A[i]][B[i]],w=1u<<i;
  while(x){U p=std::countr_zero(x);if(!m[p]){m[p]=x;pre[p]=w;break;}x^=m[p];w^=pre[p];}
  if(!x){assert(n<4);rel[n++]=w;}
 }
 assert(n==4);
 for(U i=0;i<10;i++){
  C[i]=0;for(U j=0;j<4;j++)C[i]|=((rel[j]>>i)&1)<<j;
  if(!C[i])return;
 }
 full++;
 Lin ac,bc;
 for(U i=0;i<10;i++) {ac.add(AB[A[i]][C[i]]);if(ac.r>6)return;}
 if(ac.r!=6)return;
 right++;
 for(U i=0;i<10;i++) {bc.add(m2(B[i],C[i],4));if(bc.r>7)return;}
 if(bc.r!=7)return;
 right2++;
 Lin Z;
 Q carry=0,odd=0;
 for(U i=0;i<10;i++){
  Q q=m3(A[i],B[i],C[i]);Z.add(q);carry^=odd&q;odd^=q;
 }
 assert(!odd);if(Z.r!=9)return;
 circuits++;
 if(dump){std::cout<<"circuit";for(U i=0;i<10;i++)std::cout<<" "<<(A[i]|(B[i]<<3)|(C[i]<<7));std::cout<<"\n";}
 Lin J;
 for(U j=0;j<10;j++){
  const U x=A[j],y=B[j],z=C[j];
  for(U k=0;k<3;k++)J.add(m3(1u<<k,y,z));
  for(U k=0;k<4;k++){J.add(m3(x,1u<<k,z));J.add(m3(x,y,1u<<k));}
 }
 if(!J.add(carry))return;
 ob++;
 std::cout<<"witness";
 for(U i=0;i<10;i++) std::cout<<" ("<<A[i]<<","<<B[i]<<","<<C[i]<<")";
 std::cout<<"\n";
}
void dfs(U i,U db,std::array<U,12> f,U r){
 nodes++;
 if(i==10){if(db==4&&r==6)leaf();return;}
 if(db+10-i<4||r+10-i<6)return;
 U lo=(i&&A[i]==A[i-1])?B[i-1]:1;
 U hi=std::min<U>((1u<<db),15);
 for(U b=lo;b<=hi;b++){
  U nb=db+(b>>db);assert(nb<=4);
  U q=AB[A[i]][b],rr=r;
  auto g=f;
  while(q){U p=std::countr_zero(q);if(!g[p]){g[p]=q;rr++;break;}q^=g[p];}
  if(rr>6||rr>nb+2||rr>ra[i]+3)continue;
  B[i]=b;dfs(i+1,nb,g,rr);
 }
}
int main(int argc,char**argv){
 dump=argc>1&&std::string(argv[1])=="dump";
 for(U i=1;i<8;i++)for(U j=1;j<16;j++)AB[i][j]=m2(i,j,4);
 std::vector<std::array<U,8>> G;
 for(U x=1;x<8;x++)for(U y=1;y<8;y++)if(x!=y)
 for(U z=1;z<8;z++)if(z!=x&&z!=y&&z!=(x^y)){
  std::array<U,8>T{};
  for(U j=1;j<8;j++)T[j]=((j&1)?x:0)^((j&2)?y:0)^((j&4)?z:0);
  G.push_back(T);
 }
 assert(G.size()==168);
 U reps=0,nfull=0;
 auto gen=[&](auto &self,U i,U lo)->void{
  if(i<10){for(U a=lo;a<8;a++){A[i]=a;self(self,i+1,a);}return;}
  Lin z;for(U j=0;j<10;j++){z.add(A[j]);ra[j]=z.r;}
  if(ra[9]!=3)return;
  nfull++;
  for(auto &t:G){
   std::array<U,10> E{};
   for(U j=0;j<10;j++)E[j]=t[A[j]];
   std::sort(E.begin(),E.end());
   if(E<A)return;
  }
  reps++;
  if(argc>1&&!dump&&reps!=std::stoul(argv[1]))return;
  Q n0=nodes;
  dfs(0,0,{},0);
  std::cerr<<"done "<<reps<<" nodes="<<nodes-n0<<" total="<<nodes<<" circuits="<<circuits<<" obstructed="<<ob<<'\n';
 };
 gen(gen,0,1);
 std::cout<<"A_profiles="<<reps<<" raw_full="<<nfull<<" nodes="<<nodes<<" rank6="<<leaves
    <<" full_col="<<full<<" ac6="<<right<<" bc7="<<right2<<" circuits="<<circuits<<" obstructed="<<ob<<"\n";
}
