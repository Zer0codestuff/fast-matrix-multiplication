#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_set>
#include <tuple>
using namespace std;
using u=uint64_t;
struct L{u key;unsigned v;bool operator<(const L&o)const{return make_tuple(key,v)<make_tuple(o.key,o.v);}};
static int n;
using T=array<u,3>;
using P=array<int,6>;
vector<T>A;
unordered_set<u>found;
void emit(P p){
 sort(p.begin(),p.end());
 for(int i=1;i<6;i++)if(p[i]==p[i-1])return;
 for(int h=0;h<3;h++){
   u B[6]{};int r=0;
   for(int i=0;i<6;i++){
      u a=A[p[i]][h];
      for(int k=0;k<r&&a;k++){int f=63-__builtin_clzll(B[k]);if(a>>f&1)a^=B[k];}
      if(a)B[r++]=a;
   }
   if(r==6)return;
 }
 u z=0;for(int i:p)z=(z<<9)|i;
 if(!found.insert(z).second)return;
 for(int i:p)cout<<i<<' ';cout<<'\n';
}
int main(){
 cin>>n;A.resize(n);
 for(auto&t:A)cin>>t[0]>>t[1]>>t[2];
 int nc;
 cin>>nc;
 while(nc--){
   int k;cin>>k;
   P p{};for(int j=0;j<k;j++)cin>>p[j];
   if(k==6)emit(p);
   if(k==5)for(int j=0;j<n;j++){p[5]=j;emit(p);}
   if(k==4)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){p[4]=i;p[5]=j;emit(p);}
 }
 cerr<<"short-circuit-padded count "<<found.size()<<endl;
 for(int a=0;a<3;a++){
   vector<L>R;R.reserve(n*(n-1)*(n-2)/6);
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
     if(A[i][a]==A[j][a]||A[j][a]==A[k][a]||A[i][a]==A[k][a])continue;
     R.push_back({A[i][a]^A[j][a]^A[k][a], unsigned((i<<18)|(j<<9)|k)});
   }
   sort(R.begin(),R.end());size_t pairs=0;u before=found.size();
   for(size_t l=0;l<R.size();){
     size_t r=l+1;while(r<R.size()&&R[r].key==R[l].key)r++;
     for(size_t i=l;i<r;i++){
       unsigned x=R[i].v;
       for(size_t j=i+1;j<r;j++){
         unsigned y=R[j].v;
         if((y>>18)<=(x&511))continue;
         pairs++;
         emit({int(x>>18),int((x>>9)&511),int(x&511),int(y>>18),int((y>>9)&511),int(y&511)});
       }
     }
     l=r;
   }
   cerr<<"axis "<<a<<" dictionary "<<R.size()<<" matching ordered triples "<<pairs<<" new packets "<<found.size()-before<<" total "<<found.size()<<endl;
 }
}
