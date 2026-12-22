#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
struct A{array<int8_t,16> x{};array<int,4> u{},v{};};
int R,C,r;
K enc(const array<int8_t,16>&A) {
 K ans=0;for(int i=0;i<16;++i){int u=A[i];if(u<-4||u>3)return ~K(0);ans |= K(u+4)<<(3*i);}
 return ans;
}
vector<array<int,4>> rays(int n) {
 vector<array<int,4>> ans;int m=1;for(int i=0;i<n;++i)m*=3;
 for(int k=0;k<m;++k){array<int,4> a{};int q=k,j=0;for(int i=0;i<n;++i){a[i]=q%3-1;q/=3;if(j==0)j=a[i];}if(j==1)ans.push_back(a);}
 return ans;
}
int main(){
 int capacity;
 while(cin>>R>>C>>capacity){
   assert(R<=4&&C<=4&&(capacity==2||capacity==3));
   array<int8_t,16>T{};
   for(int i=0;i<R*C;++i){int a;cin>>a;T[i]=a;}
   vector<A> P;unordered_map<K,int> find;
   for(auto a:rays(R))for(auto b:rays(C))for(int s:{1,-1}){
    A V;V.u=a;V.v=b;
    for(int i=0;i<C;++i)V.v[i]*=s;
    for(int i=0;i<R;++i)for(int j=0;j<C;++j)V.x[i*C+j]=V.u[i]*V.v[j];
    find[enc(V.x)]=P.size();P.push_back(V);
   }
   auto emit=[&](int i){while(i>=0){auto A=P[i];for(int j=0;j<R;++j)cout<<" "<<A.u[j];for(int j=0;j<C;++j)cout<<" "<<A.v[j];break;}};
   int found=0;
   for(int i=0;i<int(P.size())&& !found;++i) {
    array<int8_t,16> D{};for(int k=0;k<R*C;++k)D[k]=T[k]-P[i].x[k];
    if(find.count(enc(D))) {found=1;cout<<2;emit(i);emit(find[enc(D)]);cout<<"\n";break;}
    if(capacity==2)continue;
    for(int j=i;j<int(P.size());++j){
     array<int8_t,16> K{};for(int k=0;k<R*C;++k)K[k]=D[k]-P[j].x[k];
     auto it=find.find(enc(K));if(it!=find.end()){found=1;cout<<3;emit(i);emit(j);emit(it->second);cout<<"\n";break;}
    }
   }
   if(!found)cout<<0<<"\n";
 }
}
