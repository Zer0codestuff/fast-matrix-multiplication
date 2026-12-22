#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <utility>
#include <vector>
#include <cstdlib>
using namespace std;
struct T{vector<pair<int,long long>> f[3];};
bool accepts(int a,int b,int marker){
 bool prev=false;
 for(int h=4;h>=0;h--){
    bool hit=2*((a>>h)&1)+((b>>h)&1)==marker;
    if(prev&&hit)return false;
    prev=hit;
 }
 return true;
}
int main(){
 ifstream in("F603_GRAY_STRIDE5_ROOT_FMMZ.txt");int a,b,c,n;
 if(!(in>>a>>b>>c>>n)||a!=32||b!=32||c!=32||n!=11392) return 2;
 vector<T> W(n);vector<vector<pair<int,long long>>> by_A(1024);
 long long max_abs=0;uint64_t accumulations=0;
 for(int e=0;e<n;e++){
   long long wmax[3]{0,0,0};
   for(int j=0;j<3;j++){
      int k;if(!(in>>k)||k<=0||k>1024)return 3;
      W[e].f[j].resize(k);int prev=-1;
      for(auto&x:W[e].f[j]){
         if(!(in>>x.first>>x.second)||x.first<=prev||x.first<0||x.first>=1024||x.second==0||x.second==numeric_limits<long long>::min())return 4;
         prev=x.first;wmax[j]=max(wmax[j],llabs(x.second));
         if(j==0)by_A[x.first].push_back({e,x.second});
      }
   }
   __int128 z=(__int128)wmax[0]*wmax[1]*wmax[2]+max_abs;
   if(z>=numeric_limits<long long>::max())return 5;
   max_abs=(long long)z;
   accumulations+=(uint64_t)W[e].f[0].size()*W[e].f[1].size()*W[e].f[2].size();
 }
 if(max_abs<=0)return 9;
 vector<long long> buff(1024*1024);
 uint64_t nonzero=0;
 for(int a=0;a<1024;a++){
   fill(buff.begin(),buff.end(),0);
   for(auto [i,u]:by_A[a]){
     for(auto [b,v]:W[i].f[1]){
       long long *o=buff.data()+1024*b;long long t=u*v;
       for(auto [c,w]:W[i].f[2])o[c]+=t*w;
     }
   }
   int i=a/32,k=a%32;
   if(accepts(i,k,0))for(int j=0;j<32;j++)if(accepts(k,j,2)&&accepts(j,i,3)){
      buff[1024*(32*k+j)+(32*j+i)]--;nonzero++;
   }
   for(int i=0;i<1024*1024;i++)if(buff[i]){
      cerr<<"nonzero residual A "<<a<<" B "<<i/1024<<" C "<<i%1024<<" error "<<buff[i]<<"\n";return 7;
   }
 }
 cout<<"terms "<<n<<" exact_full_Brent_eq "<<uint64_t(1024)*1024*1024<<" residuals 0 target_monomials "<<nonzero
     <<" arithmetic_accumulations "<<accumulations<<" coefficient_overflow_bound "<<max_abs<<endl;
}
