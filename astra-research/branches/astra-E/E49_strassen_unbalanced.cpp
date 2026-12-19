#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <vector>
#include <cstdlib>
using namespace std;
using P=array<int,8>;
struct Term {P profile;int source;array<int,3> flags;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int N,delta,nPat; if(!(cin>>N>>delta>>nPat))return 1;
 int a0=N+1;auto id=[&](int a,int b,int c){return (a*a0+b)*a0+c;};
 vector<long long>A(a0*a0*a0);for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++)cin>>A[id(a,b,c)];
 vector<Term> P0;for(int i=0;i<nPat;i++){Term t;cin>>t.source>>t.flags[0]>>t.flags[1]>>t.flags[2];for(auto&j:t.profile)cin>>j;P0.push_back(t);}
 auto get=[&](int a,int b,int c){if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);return A[id(a,b,c)];};
 cout<<"[\n";bool first=true;
 for(int a=2;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){
   int key=id(a,b,c);long long rank=A[key];int imin=-1,ia=0,ib=0,ic=0;
   for(int a1=a/2;a1>0&&a-2*a1<=delta;--a1)for(int b1=b/2;b1>0&&b-2*b1<=delta;--b1)for(int c1=c/2;c1>0&&c-2*c1<=delta;--c1){
    if(a1==a/2&&b1==b/2&&c1==c/2)continue;
    int a2=a-a1,b2=b-b1,c2=c-c1;
    array<long long,8>R={get(a1,b1,c1),get(a2,b1,c1),get(a1,b2,c1),get(a2,b2,c1),get(a1,b1,c2),get(a2,b1,c2),get(a1,b2,c2),get(a2,b2,c2)};
    for(int j=0;j<nPat;j++){const auto&T=P0[j].profile; long long r=T[0]*R[0]+T[1]*R[1]+T[2]*R[2]+T[3]*R[3]+T[4]*R[4]+T[5]*R[5]+T[6]*R[6]+T[7]*R[7];
      if(r<rank){rank=r;imin=j;ia=a1;ib=b1;ic=c1;}}
   }
   if(imin<0)continue;
   if(!first)cout<<",\n";first=false;
   const auto&t=P0[imin];
   cout<<"["<<a<<","<<b<<","<<c<<","<<A[key]<<","<<rank<<","<<ia<<","<<ib<<","<<ic<<","<<t.source;
   for(int f:t.flags)cout<<","<<f;for(int n:t.profile)cout<<","<<n;cout<<"]";
 }
 cout<<"\n]\n";
}
