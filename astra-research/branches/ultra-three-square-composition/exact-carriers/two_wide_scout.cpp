#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using Rep = array<int,8>;
using Basis = array<int,4>;

void basisChoices(int n, int start, vector<int> p, vector<Basis>& out){
 if((int)p.size()!=n){for(int i=start;i<=8-(n-(int)p.size());i++){p.push_back(i);basisChoices(n,i+1,p,out);p.pop_back();}return;}
 int used=0;Basis B={};vector<pair<int,int>> free;
 for(int i=0;i<n;i++){B[i]=1<<p[i];used|=B[i];}
 for(int i=0;i<n;i++)for(int j=p[i]+1;j<8;j++)if(!(used>>j&1))free.push_back({i,j});
 for(uint32_t f=0;f<(1u<<free.size());f++){
  Basis V=B;for(int u=0;u<(int)free.size();u++)if(f>>u&1)V[free[u].first]|=1<<free[u].second;
  out.push_back(V);
 }
}

bool add(array<int,8>& B,int a) {while(a){int k=31-__builtin_clz(a);if(B[k])a^=B[k];else{B[k]=a;return true;}}return false;}
int vrank(Basis I){array<int,8>B={};int r=0;for(int a:I)r+=add(B,a);return r;}
int mask(const Rep& E,int x){int a=0;for(int i=0;i<8;i++)if(popcount((unsigned)(E[i]&x))%2)a|=1<<i;return a;}

bool feasible(const Rep&E,int target,int n,const vector<Basis>&all,Basis& witness){
 array<int,8>K={};vector<int> D; int t=0;
 for(int z=1;z<16;z++)if(popcount((unsigned)(z&target))%2){if(!t)t=mask(E,z);}else if(add(K,z))D.push_back(mask(E,z));
 if((int)D.size()!=3 || !t)return false;
 for(const auto&W:all){
  array<int,8>B={};int r=0;
  bool bad=false;
  for(int d:D){
   for(int j=0;j<n;j++)if(add(B,d&W[j]) && ++r>8-n){bad=true;break;}
   if(bad)break;
  }
  if(bad)continue;
  for(int j=0;j<n;j++)if(!add(B,t&W[j])){bad=true;break;}
  if(!bad){witness=W;return true;}
 }
 return false;
}

uint32_t key(Rep R){sort(R.begin(),R.end());uint32_t x=0;for(int i=0;i<8;i++)x|=(uint32_t)R[i]<<(4*i);return x;}
void orbit(const Rep&E,set<uint32_t>& seen){
 for(int i=0;i<5;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<7;k++)for(int l=k+1;l<8;l++){
  Basis v={E[i],E[j],E[k],E[l]};
  if(vrank(v)!=4)continue;
  array<int,4>A={0,1,2,3};
  do{
   array<int,16> R={};
   for(int u=0;u<16;u++){
    int t=0;for(int m=0;m<4;m++)if(u>>m&1)t^=v[A[m]];
    R[t]=u;
   }
   Rep O;
   for(int h=0;h<8;h++)O[h]=R[E[h]];
   seen.insert(key(O));
  }while(next_permutation(A.begin(),A.end()));
 }
}

int main(){
 vector<Basis> b3,b4;basisChoices(3,0,{},b3);basisChoices(4,0,{},b4);
 cout << "{\"subspaces3\":"<<b3.size()<<",\"subspaces4\":"<<b4.size()<<",\"representatives\":[";
 set<uint32_t> seen;int valid=0,reps=0,yes=0;
 for(int x=0;x<65536;x++){
  Rep E={1,2,4,8,0,0,0,0};for(int i=0;i<4;i++)E[4+i]=x>>(4*i)&15;
  if(find(E.begin(),E.end(),0)!=E.end())continue;
  bool bad=false;for(int z=1;z<16;z++)if(popcount((unsigned)mask(E,z))<3){bad=true;break;}if(bad)continue;
  valid++;auto k=key(E);if(seen.contains(k))continue;orbit(E,seen);
  int R3=0,R4=0;array<Basis,16> W={};
  for(int h=1;h<16;h++){
   bool v4=feasible(E,h,4,b4,W[h]);
   if(v4)R4|=1<<h;
   if(v4||feasible(E,h,3,b3,W[h]))R3|=1<<h;
  }
  Basis win={};
  for(int a=1;a<16&&!win[0];a++)for(int b=a+1;b<16&&!win[0];b++)for(int c=1;c<16&&!win[0];c++)for(int d=c+1;d<16&&!win[0];d++)
   if((R4>>a&1)&&(R4>>b&1)&&(R3>>c&1)&&(R3>>d&1)&&vrank({a,b,c,d})==4)win={a,b,c,d};
  yes+=!!win[0];
  if(reps++)cout<<",";
  cout<<"{\"E\":[";for(int i=0;i<8;i++){if(i)cout<<",";cout<<E[i];}
  cout<<"],\"v3_mask\":"<<R3<<",\"v4_mask\":"<<R4<<",\"witness\":[";
  if(win[0])for(int j=0;j<4;j++){if(j)cout<<",";cout<<"["<<win[j];for(int k:W[win[j]])cout<<","<<k;cout<<"]";}
  cout<<"]}";
 }
 cout<<"],\"systematic_full_distance\":"<<valid<<",\"representative_count\":"<<reps<<",\"yes_count\":"<<yes<<"}\n";
}
