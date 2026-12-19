#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
int p,m,q;
using Row=vector<int>;
using M=vector<Row>;
vector<int> inv;
int mod(int x){int r=x%p;return r<0?r+p:r;}
int reduce(M &s,vector<int>&piv){
 int z=0;
 for(int j=0;j<m&&z<int(s.size());j++){
  int i=z;while(i<int(s.size())&&!s[i][j])i++;
  if(i==int(s.size()))continue;
  swap(s[i],s[z]);int d=inv[s[z][j]];
  for(int a=j;a<m;a++)s[z][a]=mod(s[z][a]*d);
  for(int i0=z+1;i0<int(s.size());i0++)if(s[i0][j]){
   int h=s[i0][j];for(int a=j;a<m;a++)s[i0][a]=mod(s[i0][a]-h*s[z][a]);
  }
  piv.push_back(j);z++;
 }
 return z;
}
int main(){
 if(!(cin>>p>>m>>q)||p<3||p>=256||m<1||q<1)return 1;
 inv.resize(p);inv[1]=1;for(int x=2;x<p;x++)inv[x]=p-(p/x)*inv[p%x]%p;
 vector<array<Row,3>> N(q);
 for(auto &t:N)for(auto &u:t){u.resize(m);for(int&x:u)cin>>x;}
 unsigned possible=0;
 auto step=[&](array<int,3>a){
  int i0=0;while(!a[i0])i0++;
  M s;
  for(auto &h:N)for(int j=0;j<3;j++)if(j!=i0){
   Row u(m);for(int i=0;i<m;i++)u[i]=mod(h[j][i]-a[j]*h[i0][i]);s.push_back(u);
  }
  vector<int> piv;
  if(reduce(s,piv)==m)return;
  possible++;
  for(int j=0;j<m;j++)if(!binary_search(piv.begin(),piv.end(),j)){
   Row u(m);u[j]=1;
   for(int a0=int(piv.size())-1;a0>=0;a0--){
    int k=piv[a0],z=0;for(int i=k+1;i<m;i++)z+=s[a0][i]*u[i];u[k]=mod(-z);
   }
   for(int i:a)cout<<i<<" ";for(int i:u)cout<<i<<" ";cout<<"\n";
  }
 };
 for(int i=0;i<p;i++)for(int j=0;j<p;j++)step({1,i,j});
 for(int j=0;j<p;j++)step({0,1,j});step({0,0,1});
 cerr<<"tested "<<p*p+p+1<<" projective directions; surviving "<<possible<<"\n";
}
