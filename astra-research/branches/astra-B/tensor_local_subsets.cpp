#include <cassert>
#include <iostream>
#include <algorithm>
#include <vector>
#include <array>
#include <map>
#include <functional>
using namespace std;
using V=array<int,16>;
const int P=1009;int iv[P];
int mod(int a){a%=P;return a<0?a+P:a;}
int matrank(const vector<V>& Q,const vector<int>& ids){
 int k=ids.size(),r=0;int A[8][8]={};bool piv[8]={};
 for(int x=0;x<16;x++){
    int v[8];for(int j=0;j<k;j++)v[j]=mod(Q[ids[j]][x]);
    for(int j=0;j<k;j++)if(v[j]){
        if(piv[j]){
           int h=v[j];for(int t=j;t<k;t++)v[t]=mod(v[t]-h*A[j][t]);
        }else{
           int h=iv[v[j]];assert(h);for(int t=j;t<k;t++)A[j][t]=mod(h*v[t]);piv[j]=true;r++;break;
        }
    }
    if(r==k)return k;
 }
 return r;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int k=argc>1?atoi(argv[1]):3,N;cin>>N;assert(k<=8&&k>=3);
 vector<V>A(N),B(N),C(N);
 for(auto&U:{&A,&B,&C})for(auto& x:*U)for(int&y:x)cin>>y;
 iv[1]=1;for(int a=2;a<P;a++)iv[a]=mod(-int64_t(P/a)*iv[P%a]);
 vector<int> ids;int seen=0,num=0;map<array<int,3>,int> counts;
 function<void(int)> f=[&](int i){
    if(ids.size()==k){
       seen++;int a=matrank(A,ids),b=matrank(B,ids);if(a+b+2>2*k+1)return;int c=matrank(C,ids);
       if(a+b+c<=2*k+1){num++;counts[{a,b,c}]++;if(num<=2000){for(int j:ids)cout<<j<<' ';cout<<a<<' '<<b<<' '<<c<<'\n';}}
       return;
    }
    for(int j=i;j<=N-(k-ids.size());j++){ids.push_back(j);f(j+1);ids.pop_back();}
 };
 f(0);cout<<"TOTAL "<<seen<<' '<<num<<'\n';for(auto [k,v]:counts){cout<<"PATTERN "<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<v<<'\n';}
}
