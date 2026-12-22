#include <array>
#include <vector>
#include <iostream>
using namespace std;
constexpr int N=123;
int C[N+1][5];
int main() {
  C[0][0]=1;
  for (int i=1;i<=N;i++){C[i][0]=1;for(int j=1;j<=4;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
  vector<unsigned char> Q[5];
  for(int k=1;k<=4;k++)Q[k].resize(C[N][k]);
  int h,k,v;
  while(cin>>h>>k){int r=0;for(int j=1;j<=k;j++){cin>>v;r+=C[v][j];} Q[k][r]|=1<<h;}
  for(k=2;k<=4;k++) {
    long tested=0,passed=0;
    array<int,4> I;
    auto rec=[&](auto &rec,int depth,int from)->void {
      if(depth<k){for(int i=from;i<=N-k+depth;i++){I[depth]=i;rec(rec,depth+1,i+1);}return;}
      tested++;
      int B[3]={},A=(1<<k)-1;
      for(int p=1;p<=A;p++){
        int r=0,j=0;
        for(int i=0;i<k;i++)if((p>>i)&1)r+=C[I[i]][++j];
        int t=Q[j][r];
        for(int b=0;b<3;b++) if((t>>b)&1)B[b]|=p;
      }
      if(((B[0]&B[1])|(B[0]&B[2])|(B[1]&B[2]))!=A)return;
      passed++;cout<<k;
      for(int i=0;i<k;i++)cout<<" "<<I[i];
      for(int b=0;b<3;b++)cout<<" "<<B[b];
      cout<<"\n";
    };
    rec(rec,0,0);
    cerr<<k<<" "<<tested<<" "<<passed<<"\n";
  }
}
