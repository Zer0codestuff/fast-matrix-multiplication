#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
struct Slot {int s=0,c=0;};
int brank(const vector<int>&v){
 array<int,9>D{};int r=0;
 for(int x:v)while(x){int i=31-__builtin_clz(x);if(!D[i]){D[i]=x;r++;break;}x^=D[i];}
 return r;
}
int dyad(int a,int b){int x=0;for(int i=0;i<3;i++)if(a>>i&1)x|=b<<(3*i);return x;}
int main(){
 vector<int>U{1,2,3,4,5,6,7};
 for(int n=4;n<=7;n++){
  long long pairs=0,spaces=0,answers=0;bool shown=false;
  for(int m=0;m<128;m++)if(__builtin_popcount(m)==n){
   vector<int>A;for(int j=0;j<7;j++)if(m>>j&1)A.push_back(j+1);
   if(brank(A)!=3)continue;
   U={1,2,3,4,5,6,7};
   do{
    // Enumerate each injective length-n prefix exactly once.
    if(!is_sorted(U.begin()+n,U.end()))continue;
    ++pairs;array<Slot,9>D{};vector<int>K;
    for(int j=0;j<n;j++){
     int x=dyad(A[j],U[j]),c=1<<j;
     while(x){int i=31-__builtin_clz(x);if(!D[i].s){D[i]={x,c};break;}x^=D[i].s;c^=D[i].c;}
     if(!x)K.push_back(c);
    }
    array<int,3>C{};bool ok=true;
    for(int j=0;j<3;j++){
     int x=1<<(4*j),c=0;
     while(x){int i=31-__builtin_clz(x);if(!D[i].s)break;x^=D[i].s;c^=D[i].c;}
     if(x){ok=false;break;}C[j]=c;
    }
    if(!ok)continue;
    ++spaces;vector<int>S{0};for(int c:K){int h=S.size();for(int i=0;i<h;i++)S.push_back(S[i]^c);}
    for(int a:S)for(int b:S)for(int c:S){
     array<int,3>X{C[0]^a,C[1]^b,C[2]^c};array<int,7>Y{};
     int seen=0;bool works=true;
     for(int j=0;j<n;j++){
      int v=0;for(int k=0;k<3;k++)v|=(X[k]>>j&1)<<k;
      if(!v||(seen>>v&1)){works=false;break;}
      seen|=1<<v;Y[j]=v;
     }
     if(!works)continue;
     ++answers;
     if(!shown){
      shown=true;cout<<"witness "<<n;
      for(int j=0;j<n;j++)cout<<" "<<A[j]<<" "<<U[j]<<" "<<Y[j];
      cout<<'\n';
     }
    }
   }while(next_permutation(U.begin(),U.end()));
  }
  cout<<"stats "<<n<<" "<<pairs<<" "<<spaces<<" "<<answers<<'\n';
 }
}
