#include <array>
#include <vector>
#include <iostream>
using namespace std;
constexpr int P=1009,MAXD=25;
using V=array<int,MAXD>;
int main(){
 int D,n,s,target,free0;
 while(cin>>D>>n>>s>>target>>free0){
  if(D>MAXD)return 2;
  vector<V>X(n);vector<int>w(n),inv(P);
  for(int i=1;i<P;i++)inv[i]=(i==1?1:P-(P/i)*inv[P%i]%P);
  for(int i=0;i<n;i++){cin>>w[i];for(int j=0;j<D;j++)cin>>X[i][j];}
  array<V,6>A;array<int,6>p;
  vector<int> pref;
  long tests=0,amb=0,pass=0;
  auto residue=[&](V x,int r){
   for(int a=0;a<r;a++){
    int t=x[p[a]];if(!t)continue;
    for(int j=p[a];j<D;j++)x[j]=(x[j]+(P-t)*A[a][j])%P;
   }
   return x;
  };
  auto report=[&](int r,int flag){
   cout<<flag;
   for(int j:pref)cout<<" "<<j;
   cout<<"\n";
  };
  auto go=[&](auto &go,int d,int n0,bool bad)->void{
   if(d==s){
    tests++;
    if(bad){amb++;report(d,1);return;}
    int q=free0;
    for(int i=0;i<n;i++){
     V z=residue(X[i],d);bool z0=true;
     for(int j=0;j<D;j++)if(z[j]){z0=false;break;}
     if(z0)q+=w[i];
    }
    if(q>=target){pass++;report(d,0);}
    return;
   }
   for(int j=n0;j<=n-s+d;j++){
    pref.push_back(j);
    if(bad)go(go,d+1,j+1,true);
    else{
     V z=residue(X[j],d);int i=0;while(i<D&&!z[i])i++;
     if(i==D)go(go,d+1,j+1,true);
     else{
      p[d]=i;int t=inv[z[i]];for(int f=i;f<D;f++)z[f]=z[f]*t%P;
      A[d]=z;go(go,d+1,j+1,false);
     }
    }
    pref.pop_back();
   }
  };
  go(go,0,0,false);
  cerr<<tests<<" "<<amb<<" "<<pass<<"\n";
 }
}
