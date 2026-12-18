#include <unordered_map>
#include <vector>
#include <array>
#include <cstdint>
#include <iostream>
#include <cassert>
using namespace std;
using u64=uint64_t;
struct Term{int a,b;};
int main(){
 int n,special;array<u64,3>t{};cin>>n>>special;assert(n<=16065 && 0<=special && special<3);cin>>t[0]>>t[1]>>t[2];
 vector<u64> V;
 unordered_map<u64,Term> H;H.reserve(2*n);
 for(int i=0;i<n;i++){u64 w;int a,b;cin>>w>>a>>b;assert(!H.count(w));H[w]={a,b};V.push_back(w);}
 array<int,2> Y{};int p=0;for(int i=0;i<3;i++)if(i!=special)Y[p++]=i;
 long long trials=0,passed_first=0,good=0;
 for(u64 q:V){
   u64 d=t[Y[0]]^q,e=t[Y[1]]^q;
   u64 v0=0,v1=0,u0=0,u1=0;
   for(u64 v:V){trials++;if(H.count(v^d)){v0=v;v1=v^d;break;}}
   if(!v0)continue;
   passed_first++;
   for(u64 v:V){trials++;if(H.count(v^e)){u0=v;u1=v^e;break;}}
   if(!u0)continue;
   good++;
   if(good==1){
      cout<<"success "<<special<<" "<<Y[0]<<" "<<Y[1]<<"\n";
      for(u64 w:{q,v0,v1,u0,u1})cout<<w<<" "<<H[w].a<<" "<<H[w].b<<"\n";
   }
 }
 cout<<"queries "<<trials<<" first_successes "<<passed_first<<" both_successes "<<good<<" exhaustive 1\n";
}
