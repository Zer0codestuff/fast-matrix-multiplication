// finite search for a nonlinear 3-bit selector on F_2^3 with product banks < 8^3.
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
using A=array<int,8>;
long long a_leaves=0,a_nodes=0,b_leaves=0,b_nodes=0,b_tuples=0;
long long minprod=1000000000;
void scanA(int t,A &bank,A &v) {
    ++a_nodes;
    if(t==8){
        ++a_leaves;
        long long val=8;for(int i=4;i<8;i++)val*=__builtin_popcount((unsigned)bank[i]);
        if(val<minprod){minprod=val;cout<<"line best "<<val<<" picks ";for(auto x:v)cout<<x<<" ";cout<<endl;}
        return;
    }
    int x=t&1,y=t&2,z=t&4;
    for(int d=0;d<8;d++){
        v[t]=d;
        A next=bank;
        next[4] |= 1<<d;
        next[5] |= 1<<(d^y^z);
        next[6] |= 1<<(d^x^z);
        next[7] |= 1<<(d^x^y);
        scanA(t+1,next,v);
    }
}
int ds[4];
int row[16][4],nrow;
bool scanB(int t,int a,int b,int c){
    ++b_nodes;
    if(t==8){++b_leaves;return true;}
    for(int j=0;j<nrow;j++){
        int x=a|(1<<(t^row[j][0]^row[j][1]));
        int y=b|(1<<(t^row[j][0]^row[j][2]));
        int z=c|(1<<(t^row[j][1]^row[j][2]));
        if(__builtin_popcount((unsigned)x)>3||__builtin_popcount((unsigned)y)>3||__builtin_popcount((unsigned)z)>3)continue;
        if(scanB(t+1,x,y,z)){cout<<"quadrangle picks t="<<t<<" row="<<j<<endl;return true;}
    }
    return false;
}
int main(){
    A bank{},v{}; for(int i=4;i<8;i++)bank[i]=1;
    scanA(1,bank,v);
    cout<<"line nodes "<<a_nodes<<" leaves "<<a_leaves<<" min product "<<minprod<<endl;
    if(minprod<512) return 1;
    for(ds[0]=1;ds[0]<8;ds[0]++)for(ds[1]=1;ds[1]<8;ds[1]++)for(ds[2]=1;ds[2]<8;ds[2]++)for(ds[3]=1;ds[3]<8;ds[3]++){
        ++b_tuples;nrow=0;
        for(int mask=0;mask<16;mask++){
            int t=0;for(int j=0;j<4;j++){row[nrow][j]=((mask>>j)&1)?ds[j]:0;t^=row[nrow][j];}
            if(t==0)++nrow;
        }
        if(scanB(1,1,1,1)){cout<<"QUADRANGLE SUCCESS directions ";for(auto x:ds)cout<<x<<" ";cout<<endl;return 1;}
    }
    cout<<"quadrangle direction tuples "<<b_tuples<<" nodes "<<b_nodes<<" leaves "<<b_leaves<<endl;
    cout<<"ALL STRICT CASES EXCLUDED\n";
}

