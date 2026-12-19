// Emit every four-label dependent set whose quotient projective directions
// form a circuit. False positives from a finite linear hash are allowed and
// tested against the full input by the calling verifier.
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <array>
using namespace std;
constexpr int P=1009;
int inv[P];int mod(int x){return ((x%P)+P)%P;}
struct V{vector<int> v;array<int,4> h;};
uint64_t key(const array<int,4>& z){
 int first=0;for(int x:z)if(x){first=x;break;}
 uint64_t t=0;for(int x:z)t=P*t+mod(x*inv[first]);return t;
}
int main(){
 int n,d;if(!(cin>>n>>d))return 1;
 for(int i=1;i<P;i++)inv[i]=(i==1?1:P-(P/i)*inv[P%i]%P);
 vector<V> x(n);
 for(auto &v:x){v.v.resize(d);for(int &b:v.v)cin>>b;for(int i=0;i<4;i++){int p=2+i,s=0;for(int a:v.v)s=mod(s*p+a);v.h[i]=s;}}
 for(int a=0;a<n;a++){
  int pi=0;while(pi<d&&!x[a].v[pi])pi++;
  if(pi==d)continue;
  auto Y=x;
  for(int b=a+1;b<n;b++){int v=mod(x[b].v[pi]*inv[x[a].v[pi]]);for(int j=0;j<d;j++)Y[b].v[j]=mod(x[b].v[j]-v*x[a].v[j]);for(int j=0;j<4;j++)Y[b].h[j]=mod(x[b].h[j]-v*x[a].h[j]);}
  for(int b=a+1;b<n;b++){
   int pj=0;while(pj<d&&!Y[b].v[pj])pj++;
   if(pj==d)continue;
   unordered_map<uint64_t,vector<int>> groups;
   for(int c=b+1;c<n;c++){
    int v=mod(Y[c].v[pj]*inv[Y[b].v[pj]]);array<int,4> z;
    for(int j=0;j<4;j++)z[j]=mod(Y[c].h[j]-v*Y[b].h[j]);
    auto &g=groups[key(z)];
    for(int k:g){
     // Eliminate false positives and lower-cardinality dependence.
     int f=mod(Y[k].v[pj]*inv[Y[b].v[pj]]);int s=0,t=0;
     for(int j=0;j<d;j++){
      int v1=mod(Y[c].v[j]-v*Y[b].v[j]),v2=mod(Y[k].v[j]-f*Y[b].v[j]);
      if(!s&&!t){s=v1;t=v2;if((s==0)!=(t==0))goto next;}
      else if(mod(s*v2-t*v1))goto next;
     }
     if(s&&t)cout<<a<<" "<<b<<" "<<k<<" "<<c<<"\n";
     next:;
    }
    g.push_back(c);
   }
  }
 }
}
