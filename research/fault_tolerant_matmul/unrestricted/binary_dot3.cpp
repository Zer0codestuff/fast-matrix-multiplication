#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using P=uint32_t;
struct Pivot{
 array<P,8>b{};int r=0;
 void add(P x){while(x){int j=31-__builtin_clz(x);if(b[j])x^=b[j];else{b[j]=x;r++;return;}}}
};
bool rank3(const array<P,3>& product, Pivot base){int r=base.r;for(P x:product)base.add(x);return base.r==r+3;}
int main(){
 vector<array<int,7>> G;array<int,7> c{};set<array<int,7>> seen;
 vector<array<int,7>> perms;
 for(int u=1;u<8;u++)for(int v=1;v<8;v++)for(int w=1;w<8;w++){
  Pivot b;b.add(u);b.add(v);b.add(w);if(b.r!=3)continue;
  array<int,7> perm{};for(int z=1;z<8;z++)perm[z-1]=((z&1)?u:0)^((z&2)?v:0)^((z&4)?w:0);perms.push_back(perm);
 }
 assert(perms.size()==168);
 auto gen=[&](auto &self,int j,int total)->void{
  if(j==7){if(total!=8||seen.count(c))return;G.push_back(c);for(auto p:perms){array<int,7>t{};for(int i=0;i<7;i++)t[p[i]-1]=c[i];seen.insert(t);}return;}
  for(int x=0;x<=2;x++)if(total+x<=8){c[j]=x;self(self,j+1,total+x);}
 };gen(gen,0,0);
 vector<array<P,3>> bases;
 for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)for(int d=b+1;d<8;d++){
  int ij[3]{a,b,d};vector<pair<int,int>>free;
  for(int i=0;i<3;i++)for(int z=ij[i]+1;z<8;z++)if(z!=a&&z!=b&&z!=d)free.push_back({i,z});
  assert(free.size()<=15);
  for(int s=0;s<(1<<free.size());s++){array<P,3>x{1u<<a,1u<<b,1u<<d};for(int c=0;c<int(free.size());c++)if((s>>c)&1)x[free[c].first]|=1u<<free[c].second;
   if((x[0]|x[1]|x[2])==255)bases.push_back(x);}
 }
 long long checked=0,passed=0;
 for(auto counts:G){
  array<P,3> K{};vector<P> classes;int z=0;
  for(int t=1;t<=7;t++)if(counts[t-1]){
   P row=0;for(int j=0;j<counts[t-1];j++){row|=1u<<z;z++;}
   classes.push_back(row);for(int j=0;j<3;j++)if((t>>j)&1)K[j]|=row;
  }
  for(const auto &V:bases){checked++;Pivot Aspace;for(P k:K)for(P v:V)Aspace.add(k&v);
   if(Aspace.r>5)continue;passed++;
   for(int c=1;c<(1<<classes.size());c++){
    P x=0;for(int j=0;j<int(classes.size());j++)if((c>>j)&1)x|=classes[j];
    if(!rank3({x&V[0],x&V[1],x&V[2]},Aspace))continue;
    vector<P> legal;
    for(P u=1;u<256;u++){bool ok=true;for(P z:Aspace.b)if(__builtin_parity(u&z)){ok=false;break;}if(ok)legal.push_back(u);}
    for(int i=0;i<int(legal.size());i++)for(int j=i+1;j<int(legal.size());j++)for(int k=j+1;k<int(legal.size());k++){
      array<P,3> U{legal[i],legal[j],legal[k]};
      if((U[0]|U[1]|U[2])!=255)continue;Pivot d;for(P y:U){P w=0;for(int t=0;t<3;t++)w|=P(__builtin_parity(x&y&V[t]))<<t;d.add(w);}
      if(d.r!=3)continue;
      cout<<"YES counts";for(int c:counts)cout<<" "<<c;cout<<" K";for(P k:K)cout<<" "<<k;cout<<" U";for(P u:U)cout<<" "<<u;cout<<" V";for(P v:V)cout<<" "<<v;cout<<" target "<<x<<endl;return 0;
    }
   }
  }
 }
 cout<<"NO orbits "<<G.size()<<" full-support right rowspaces "<<bases.size()<<" tested "<<checked<<" low Schur span "<<passed<<endl;
}
