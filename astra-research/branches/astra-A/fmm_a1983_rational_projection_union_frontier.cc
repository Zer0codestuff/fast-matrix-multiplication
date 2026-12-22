#include <array>
#include <set>
#include <cstdint>
#include <vector>
#include <bitset>
#include <iostream>
using namespace std;
struct W{int a,b,c;};
struct S{int r; array<int,8> v; bitset<256> l,k;};
int main(){
 vector<W>P;static int key[256][256];
 static vector<int> at[256];static bitset<256> mask[10795];
 for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if(b<(a^b)){
  int c=a^b,n=P.size();P.push_back({a,b,c});
  for(int x:{a,b,c}) {at[x].push_back(n);mask[n].set(x);}
  for(int x:{a,b,c})for(int y:{a,b,c})key[x][y]=n;
 }
 for (auto &M:mask) M.set(0);
 int n,threshold;
 while(cin>>n>>threshold){
  set<array<uint64_t,6>> out;long accepted=0;
  vector<S>F(n);
  for(auto &s:F){cin>>s.r;for(int &v:s.v)cin>>v;
   for(int a=0,v;a<(1<<s.r);a++) {cin>>v;s.l.set(v);}
   for(int a=0,v;a<(1<<s.r);a++) {cin>>v;s.k.set(v);}
  }
  int best=-1,bl=0,br=0;long sum=0;
  static int plane[10795],line[256]; 
  for(int j=0;j<(int)P.size();j++){
   fill(plane,plane+P.size(),0);fill(line,line+256,0);
   auto [a,b,c]=P[j]; int all=0;
   // Domain = orthogonal complement of omitted right 2-plane.
   vector<int> in;
   for(int x=1;x<256;x++)if(!__builtin_parity(a&x)&&!__builtin_parity(b&x)){
    bool add=true;
    for(int y=1;y<(1<<(int)in.size());y++){
     int z=0;for(int u=0;u<(int)in.size();u++)if((y>>u)&1)z^=in[u];
     if(z==x){add=false;break;}
    }
    if(add)in.push_back(x);
   }
   for(auto &s:F){
    int dR=(mask[j]&s.k).count(); // cardinality 1,2,4
    if(s.r==4&&dR<4)continue;
    int need=s.r-(dR==4?2:dR==2?1:0);
    if(need>2)continue;
    int p=0,q=0;bool fail=false;
    for(int x:in){
     int v=0;for(int u=0;u<8;u++)if((x>>u)&1)v^=s.v[u];
     if(!v||v==p||v==q||v==(p^q))continue;
     if(!p)p=v;else if(!q)q=v;else{fail=true;break;}
    }
    if(fail)continue;
    if(q){
     auto z=key[p][q];
     int dL=(mask[z]&s.l).count();
     if(dL>=(1<<max(0,need)))plane[z]++;
    }else if(p){
     if(need<=1){if(need==0||s.l[p])line[p]++;
      else for(int z:at[p]) if((mask[z]&s.l).count()>=2)plane[z]++;
     }else for(int z:at[p]) if((mask[z]&s.l).count()>=4)plane[z]++;
    }else if(need<=0)all++;
    else if(need==2){
     vector<int> x;
     for(int z=1;z<256;z++)if(s.l[z])x.push_back(z);
     for(int a:x)for(int b:x)if(a<b&&b<(a^b))plane[key[a][b]]++;
    }else{
     vector<int>x;for(int z=1;z<256;z++)if(s.l[z]){line[z]++;x.push_back(z);}
     // need==1 means r<=2, so the 3-line double count arises only if K_L is S_L itself.
     if(x.size()==3)plane[key[x[0]][x[1]]]-=2;
    }
   }
   for(int i=0;i<(int)P.size();i++){
    auto [x,y,z]=P[i];
    int v=all+plane[i]+line[x]+line[y]+line[z];
    sum+=v;
    if(v>best){best=v;bl=i;br=j;}
    if(v<threshold)continue;
    accepted++;
    array<uint64_t,6> dying={};int ct=0;
    for(int id=0;id<n;id++){
     const auto &s=F[id];
     int dl=(mask[i]&s.l).count(),dr=(mask[j]&s.k).count();
     if((dl*dr)<(1<<s.r))continue;
     bool yes=true;
     for(int x:in){
      int y=0;for(int u=0;u<8;u++)if((x>>u)&1)y^=s.v[u];
      if(!mask[i][y]){yes=false;break;}
     }
     if(yes){dying[id/64]|=1ULL<<(id%64);ct++;}
    }
    if(ct!=v){cerr<<"FAIL "<<i<<" "<<j<<" "<<v<<" "<<ct<<"\n";return 1;}
    out.insert(dying);
   }
  }
  cout<<best<<" "<<accepted<<" "<<out.size()<<"\n";
  for(auto &x:out){for(uint64_t a:x)cout<<a<<" ";cout<<"\n";}
 }
}
