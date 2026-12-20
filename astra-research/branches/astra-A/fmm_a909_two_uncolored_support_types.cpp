#include <array>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
#include <iostream>
using namespace std;
using P=array<int,4>;
struct Types{P a,b;};
int mask[]={0,1,2,3,3},dim[]={0,1,1,1,2};
bool ok(int dt,int a,int b){
 if(!dt||!a||!b)return true;
 int A=mask[a],B=mask[b];
 if(dt==1||dt==2)return !(A&B&dt);
 return dim[a]+dim[b]<=2 && (!(A&B)||(A==3&&B==3));
}
int main(){
 vector<P> G;
 for(int k=0;k<256;k++){
  P a;int count[4]={};bool f=true;int top=0;
  for(int j=0;j<4;j++){a[j]=(k>>(2*j))&3;if(a[j]>top||(j==0&&a[j]))f=false;top=max(top,a[j]+1);if(++count[a[j]]>2)f=false;}
  if(f)G.push_back(a);
 }
 map<P,set<array<int,4>>> Ds;map<int,long> count;
 for(auto p:G)for(auto q:G){
   int S[4][4];
   for(int i=0;i<4;i++)for(int j=0;j<4;j++)S[i][j]=(p[i]!=p[j])|((q[i]!=q[j])<<1);
   P a{},b{};
   auto dfs=[&](auto &self,int i)->void{
     if(i==4){
      int d=0;P A,B,Z;array<int,4> flags{};
      for(int j=0;j<4;j++){d+=dim[a[j]]+dim[b[j]];A[j]=3*dim[a[j]]+dim[b[j]];
       B[j]=3*dim[b[j]]+dim[a[j]];Z[j]=A[j];}
      if(d<6)return;
      count[d]++;
      sort(A.begin(),A.end());sort(B.begin(),B.end());auto D=min(A,B);
      array<int,4>I={0,1,2,3};
      do {
       P r{},s{};
       for(int t=0;t<4;t++){int j=I[t];r[t]=A==D?Z[j]:3*dim[b[j]]+dim[a[j]];
          s[t]=A==D ? ((a[j]&&a[j]!=3)?1:0)+((b[j]&&b[j]!=3)?2:0) :
                       ((a[j]&&a[j]!=3)?2:0)+((b[j]&&b[j]!=3)?1:0);}
       if(r==D){Ds[D].insert(s);break;}
      }while(next_permutation(I.begin(),I.end()));
      return;
     };
     for(int x=0;x<5;x++)for(int y=0;y<5;y++){
      bool z=true;
      for(int j=0;j<i&&z;j++){
       if(!S[i][j])z=a[j]==x&&b[j]==y;
       else z=ok(S[i][j],x,b[j])&&ok(S[i][j],a[j],y);
      }
      if(z){a[i]=x;b[i]=y;self(self,i+1);}
     }
   };
   dfs(dfs,0);
 }
 cerr<<"partitions "<<G.size()<<" profiles "<<Ds.size();
 for(auto [d,n]:count)cerr<<" D"<<d<<":"<<n;
 cerr<<"\n";
 for(auto [D,Vs]:Ds)for(auto Q:Vs){for(int x:D)cout<<x<<" ";for(int x:Q)cout<<x<<" ";cout<<"\n";}
}
