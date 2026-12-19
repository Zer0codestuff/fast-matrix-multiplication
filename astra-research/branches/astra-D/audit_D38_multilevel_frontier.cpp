#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
struct PF{int i;array<uint32_t,2> m;};
struct Z{int t,f,w;array<uint8_t,24>d;};
struct W{int rank,id;array<int,3>dims;array<vector<PF>,3>F;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int N,S,M;cin>>N>>S>>M;
 int P=N+1;vector<int>A(P*P*P);
 auto ind=[&](int a,int b,int c){if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);return (a*P+b)*P+c;};
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){int v;cin>>v;A[ind(a,b,c)]=v;}
 for(int a=1;a<=N;a++)for(int b=1;b<=N;b++)for(int c=1;c<=N;c++)
     if(a>b||b>c) A[(a*P+b)*P+c]=A[ind(a,b,c)];
 vector<array<int,14>>R(P*P*P);
 for(int a=1;a<=S;a++)for(int b=a;b<=S;b++)for(int c=b;c<=S;c++){int i=ind(a,b,c);R[i].fill(-1);R[i][0]=R[i][1]=R[i][2]=R[i][3]=A[i];}
 for(int u=0;u<M;u++){
  W O;cin>>O.id>>O.rank;for(int &x:O.dims)cin>>x;
  for(int j=0;j<3;j++){int n;cin>>n;auto &V=O.F[j];V.resize(n);for(auto &z:V)cin>>z.i>>z.m[0]>>z.m[1];}
  array<vector<vector<Z>>,3>Zall;
  for(int j=0;j<3;j++){
   int d=O.dims[j];Zall[j].resize(S+1);
   for(int n=d;n<=S;n++){
    vector<array<int,3>> widths;int q=n/d,r=n%d;
    if(d==2) widths.push_back({q,q+r,0});
    else{
      widths.push_back({q,q+(r==2),q+(r>0)});
      for(int x=max(1,q-2);x<=q;x++)for(int y=x;y<=n/2;y++){int z=n-x-y;if(z<y||z-x>3)continue;
        if(array<int,3>{x,y,z}!=widths[0])widths.push_back({x,y,z});
      }
    }
    map<array<uint8_t,24>,Z> C;
    for(int w=0;w<(int)widths.size();w++)for(PF x:O.F[j]){
      Z z;z.f=x.i;z.w=w;bool two=d==2||widths[w][0]==widths[w][1]||widths[w][1]==widths[w][2];
      z.t=(two?1:0)+(x.i<0||d==2?2:0);z.d.fill(0);
      for(int t=0;t<O.rank;t++){unsigned b=1u<<t;int a=((x.m[0]&b)!=0)+((x.m[1]&b)!=0);z.d[t]=widths[w][d-1-a];}
      auto [it,ins]=C.try_emplace(z.d,z);
      if(!ins){
         int mode=it->second.t|z.t;
         if(it->second.t==0&&z.t>0)it->second=z;
         it->second.t=mode;
      }
    }
    for(auto &k:C)Zall[j][n].push_back(k.second);
    if(O.dims[j]==3 && n==S) cerr<<"source / axis / max combined profiles "<<O.id<<" "<<j<<" "<<C.size()<<"\n";
   }
  }
  for(int a=O.dims[0];a<=S;a++)for(int b=O.dims[1];b<=S;b++)for(int c=O.dims[2];c<=S;c++){
   auto &H=R[ind(a,b,c)];const auto &Zs=Zall[2][c];
   array<int,24> mz;mz.fill(INT_MAX);
   for(auto &z:Zs)for(int t=0;t<O.rank;t++)mz[t]=min(mz[t],(int)z.d[t]);
   for(auto &x:Zall[0][a])for(auto &y:Zall[1][b]){
     int mode=x.t&y.t;int mx=H[3];
     if(mode&1)mx=max(mx,H[1]);
     if(mode&2)mx=max(mx,H[2]);
     array<const int*,24> cost;int lo=0;
     for(int t=0;t<O.rank;t++){
       cost[t]=A.data()+(x.d[t]*P+y.d[t])*P;lo+=cost[t][mz[t]];
     }
     if(lo>=mx)continue;
     for(auto &z:Zs){
      int zz=z.t&mode;mx=H[3];if(zz&1)mx=max(mx,H[1]);if(zz&2)mx=max(mx,H[2]);
      if(lo>=mx)continue;
      int s=0;for(int t=0;t<O.rank;t++){s+=cost[t][z.d[t]];if(s>=mx)break;}
      if(s<H[1]&&(zz&1))H[1]=s;
      if(s<H[2]&&(zz&2))H[2]=s;
      if(s<H[3]){H[3]=s; H[4]=O.id;H[5]=a;H[6]=b;H[7]=c;H[8]=x.f;H[9]=x.w;H[10]=y.f;H[11]=y.w;H[12]=z.f;H[13]=z.w;}
     }
   }
  }
  cerr<<"done "<<O.id<<"\n";
 }
 for(int a=1;a<=S;a++)for(int b=a;b<=S;b++)for(int c=b;c<=S;c++){
   auto&H=R[ind(a,b,c)];if(H[3]<min(H[1],H[2])){
    cout<<a<<" "<<b<<" "<<c;for(int v:H)cout<<" "<<v;cout<<"\n";
   }
 }
}
