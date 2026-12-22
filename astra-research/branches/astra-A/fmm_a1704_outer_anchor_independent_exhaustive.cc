#include <array>
#include <vector>
#include <iostream>
using namespace std;
constexpr int N=132;
int choose[N+1][5];
int main() {
    for(int i=0;i<=N;i++){choose[i][0]=1;for(int j=1;j<=4 && j<=i;j++) choose[i][j]=(i?choose[i-1][j]:0)+(i?choose[i-1][j-1]:0);}
    vector<unsigned char> circuits[5];
    for(int k=2;k<=4;k++)circuits[k].resize(choose[N][k]);
    int h,k;
    while(cin>>h>>k){
       int c=0;
       for(int j=1, i;j<=k;j++){cin>>i;c+=choose[i][j];}
       circuits[k][c]|=1<<h;
    }
    int counts[5]={},tested[5]={};
    auto go=[&](auto &go,array<int,4>& I,int k,int have,int start)->void{
        if(have<k){
           for(int i=start;i<=N-k+have;i++){I[have]=i;go(go,I,k,have+1,i+1);}
           return;
        }
        tested[k]++;
        int B[3]={};const int all=(1<<k)-1;
        for(int P=1;P<=all;P++){
           int t=0,j=0;
           for(int s=0;s<k;s++)if((P>>s)&1)t+=choose[I[s]][++j];
           if(j<2)continue;
           unsigned f=circuits[j][t];
           for(int h=0;h<3;h++)if((f>>h)&1)B[h]|=P;
        }
        if(((B[0]&B[1])|(B[0]&B[2])|(B[1]&B[2]))!=all)return;
        counts[k]++;
        cout<<k;
        for(int j=0;j<k;j++)cout<<" "<<I[j];
        cout<<" "<<B[0]<<" "<<B[1]<<" "<<B[2]<<"\n";
    };
    for(int k=1;k<=4;k++){array<int,4>I;go(go,I,k,0,0);}
    for(int k=1;k<=4;k++)cerr<<"k="<<k<<" checked="<<tested[k]<<" candidates="<<counts[k]<<"\n";
}
