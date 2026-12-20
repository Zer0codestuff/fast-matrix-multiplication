#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
using namespace std;
#ifndef F293PRIME
#define F293PRIME 251
#endif
constexpr int P=F293PRIME,L=64;
struct Sp {
 int d=0,n=0;uint64_t used=0;array<int,9> piv{};
 array<array<int,L>,9> e{};
};
int inv0[P],dim0[3],gk,N,lim=0,mode=0;
array<array<array<int,L>,64>,3> col;
array<int,9> order;long long calls[10],leaves=0,allbad=0;bool first=true;
inline bool extend(Sp &V,const array<int,L> &col0){
 array<int,L>x=col0;
 for(int k=0;k<V.n;k++){
   const int c=x[V.piv[k]];
   if(!c)continue;
   for(int j=V.piv[k];j<V.d;j++){
     int z=x[j]+(P-c)*V.e[k][j];
     x[j]=z%P;
   }
 }
 int row=0;while(row<V.d&&!x[row])row++;
 if(row==V.d)return false;
 const int i=inv0[x[row]];for(int j=row;j<V.d;j++)x[j]=x[j]*i%P;
 V.piv[V.n]=row;V.e[V.n]=x;V.n++;return true;
}
void dfs(int k,int i0,const Sp &B,const Sp &C,const Sp &A){
 calls[k]++;
 if(k==gk){
   leaves++;
   if(B.n<gk&&C.n<gk&&A.n<gk){
     if(!first)cout<<",";
     first=false;cout<<"[";
     for(int q=0;q<gk;q++)cout<<(q?",":"")<<order[q];
     cout<<"]";allbad++;
   }
   return;
 }
 for(int i=i0;i<=N-gk+k;i++){
    order[k]=i;
    Sp b=B;extend(b,col[1][i]);
    if((lim&&b.n>lim)||(k+1==gk&&b.n==gk))continue;
    Sp c=C;extend(c,col[2][i]);
    if((lim&&c.n>lim)||(k+1==gk&&(c.n==gk||mode&&(c.n!=b.n))))continue;
    Sp a=A;extend(a,col[0][i]);
    if((lim&&a.n>lim)||(k+1==gk&&a.n==gk))continue;
    dfs(k+1,i+1,b,c,a);
 }
}
int main(int argc,char **argv){
 if(argc>1)lim=atoi(argv[1]);
 if(argc>2)mode=atoi(argv[2]);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 cin>>gk>>N>>dim0[0]>>dim0[1]>>dim0[2];
 if(gk<2||gk>8||N>64)return 1;
 for(int i=1;i<P;i++) for(int j=1;j<P;j++)if(i*j%P==1){inv0[i]=j;break;}
 for(int j=0;j<3;j++)for(int i=0;i<N;i++)for(int r=0;r<dim0[j];r++)cin>>col[j][i][r];
 Sp A,B,C;A.d=dim0[0];B.d=dim0[1];C.d=dim0[2];
 cout<<"{\"simultaneous_defects\":[";
 dfs(0,0,B,C,A);
 cout<<"],\"counts\":[";
 for(int i=0;i<=gk;i++)cout<<(i?",":"")<<calls[i];
 cout<<"],\"all_defective\":"<<allbad<<"}\n";
}
