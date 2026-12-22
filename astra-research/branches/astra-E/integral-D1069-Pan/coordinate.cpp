#include <iostream>
#include <algorithm>
#include <vector>
#include <array>
#include <cstdint>
using namespace std;
int c[49][49][49];
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 for(int i=1;i<=48;++i)for(int j=1;j<=48;++j)for(int k=1;k<=48;++k)cin>>c[i][j][k];
 int n,best;cin>>n>>best;uint64_t roles=0,explicit0=0;
 int a0=-1,b0=-1,c0=-1,h0=-1;
 for(int h=0;h<n;++h){
    int r;cin>>r;array<vector<array<int,48>>,3> X;
    int mi[3][48];for(auto& x:mi)fill(x,x+48,48);
    for(int a=0;a<3;++a){int k;cin>>k;X[a].resize(k);
       for(auto& q:X[a])for(int j=0;j<r;++j){cin>>q[j];mi[a][j]=min(mi[a][j],q[j]);}}
    roles+=uint64_t(X[0].size())*X[1].size()*X[2].size();
    for(int i=0;i<int(X[0].size());++i){
       const auto &U=X[0][i];int first=0;
       for(int s=0;s<r;++s)first+=c[U[s]][mi[1][s]][mi[2][s]];
       if(first>=best)continue;
       for(int j=0;j<int(X[1].size());++j){
         const auto &V=X[1][j];int sec=0;
         for(int s=0;s<r;++s)sec+=c[U[s]][V[s]][mi[2][s]];
         if(sec>=best)continue;
         for(int k=0;k<int(X[2].size());++k){
           ++explicit0;
           int v=0;for(int s=0;s<r;++s){
             v+=c[U[s]][V[s]][X[2][k][s]];if(v>=best)break;
           }
           if(v<best){best=v;a0=i;b0=j;c0=k;h0=h;}
         }
       }
    }
 }
 cout<<best<<" "<<h0<<" "<<a0<<" "<<b0<<" "<<c0<<" "<<roles<<" "<<explicit0<<"\n";
}
