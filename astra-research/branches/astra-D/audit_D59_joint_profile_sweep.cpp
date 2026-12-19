#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
using namespace std;
struct Win{int r=0,na=0,b=0,c=0,l=0,i=0;};
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int N;if(!(cin>>N))return 2;int S=N+1;vector<int>A(S*S*S);vector<Win>B(A.size());auto idx=[S](int a,int b,int c){array<int,3>t={a,b,c};sort(t.begin(),t.end());return (t[0]*S+t[1])*S+t[2];};
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){int k=idx(a,b,c);cin>>A[k]; B[k].r=A[k];}
 vector<array<int,6>> T[7];for(int i=0;i<7;i++){int k;cin>>k;T[i].resize(k);for(auto& x:T[i])for(int&v:x)cin>>v;}
 int seen=0;for(int a=3;a<=N;a++)for(int b=1;b<=N/4;b++)for(int c=7;c<=N;c++){int q=c/7,r=c%7,k=idx(a,4*b,c);auto& W=B[k];for(int l=1;l<(a+1)/2;l++){
 int h=a-l;array<int,6>P;for(int m=0;m<3;m++){P[m]=A[idx(l,b,2*q+m)];P[m+3]=A[idx(h,b,2*q+m)];}if(W.r<=23*(*min_element(P.begin(),P.end())))continue;seen++;
 int i=0;for(auto&K:T[r]){int cost=0;for(int m=0;m<6;m++)cost+=K[m]*P[m];if(cost<W.r)W={cost,a,b,c,l,i};i++;}
 }}
 cout<<seen<<'\n';for(auto z:B)if(z.na)cout<<z.r<<' '<<z.na<<' '<<z.b<<' '<<z.c<<' '<<z.l<<' '<<z.i<<'\n';
}
