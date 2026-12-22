#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
int joinmask(int a,int b){
 int c=0;
 for(int u=a;u;u&=u-1)for(int v=b;v;v&=v-1)c|=1<<(__builtin_ctz(u)^__builtin_ctz(v));
 return c;
}
int main(){
 set<int> sub={1};
 for(int h=0;h<4;++h){auto copy=sub;for(int a:copy)for(int i=1;i<16;++i)sub.insert(joinmask(a,1|(1<<i)));}
 assert(sub.size()==67);
 vector<int> V(sub.begin(),sub.end()),o;
 int J[67][67],H[67];map<int,int>L;
 for(int i=0;i<67;++i)L[V[i]]=i;
 for(int i=0;i<67;++i)for(int j=0;j<67;++j)J[i][j]=L.at(joinmask(V[i],V[j]));
 for(int i=0;i<67;++i){
  int w=V[i],k=__builtin_popcount(w);
  if(w&2){H[i]=8;continue;}
  if(k==1){H[i]=0;continue;}
  bool U=true;for(int a=1;a<16;a+=2)if(w>>a&1)U=false;
  H[i]=U?(k==2?5:k==4?7:8):(k==2?3:k==4?6:7);
 }
 auto info=[&](int a,int b,int e){return H[J[a][e]]+H[J[b][e]]-H[e]-H[J[J[a][b]][e]];};
 auto ZY=[&](int a,int b,int c,int d,int e){return info(a,b,e)+info(a,J[c][d],e)+3*info(c,d,J[a][e])+info(c,d,J[b][e])-2*info(c,d,e);};
 uint64_t checks=0,zeros=0,bad=0;
 int minscore=100;
 for(int e=0;e<67;e++){
  o.clear();for(int i=0;i<67;++i)if(J[i][e]==i)o.push_back(i);
  for(int a:o)for(int b:o)for(int c:o)for(int d:o){
   int v=ZY(a,b,c,d,e);
   minscore=min(minscore,v);++checks;zeros+=v==0;
   if(v<0 && bad++<32)cerr<<V[a]<<" "<<V[b]<<" "<<V[c]<<" "<<V[d]<<" | "<<V[e]<<" = "<<v<<"/8\n";
  }
 }
 cout<<"checks "<<checks<<" zeros "<<zeros<<" negative "<<bad<<" minimum "<<minscore<<"/8\n";
}
