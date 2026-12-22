#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <algorithm>
using namespace std;
using K=uint64_t;
constexpr int n=48,d=16,dc=120,D=dc*dc,L=(D+31)/32;
using Row=array<K,L>;
int m(int a,int b){
 if(!a||!b)return 0;
 if(a==1)return b;
 if(b==1)return a;
 return a==b?(a^1):1;
}
K xt(K x){return ((x&0x5555555555555555ULL)<<1)^((x&0xAAAAAAAAAAAAAAAAULL)>>1)^(x&0xAAAAAAAAAAAAAAAAULL);}
array<unsigned char,dc> wedge(uint32_t x,uint32_t y){
 array<unsigned char,dc>B;int c=0;
 for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)
   B[c++]=m(x>>(2*i)&3,y>>(2*j)&3)^m(x>>(2*j)&3,y>>(2*i)&3);
 return B;
}
uint32_t V[3][48][4];
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream in(argv[1]);
 for(auto& a:V)for(auto& b:a)for(auto& z:b){in>>z;assert(z);}
 assert(in);
 vector<array<Row,3>> R;
 R.reserve(n*(n-1)/2);
 for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)
 for(int u=0;u<4;u++)for(int v=0;v<4;v++){
   R.clear();array<int,D> ix;ix.fill(-1);
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
     auto A=wedge(V[a][i][u],V[a][j][u]);auto B=wedge(V[b][i][v],V[b][j][v]);Row z{};
     for(int s=0;s<dc;s++)if(A[s])
       for(int t=0;t<dc;t++)if(B[t]){
         int k=s*dc+t;z[k/32]|=K(m(A[s],B[t]))<<(2*(k%32));
       }
     for(int s=0;s<L;s++)while(z[s]){
       int p=__builtin_ctzll(z[s])>>1,k=32*s+p;int e=(z[s]>>(2*p))&3;
       int q=ix[k];
       if(q>=0){
         auto &y=R[q][e-1];
         for(int l=s;l<L;l++)z[l]^=y[l];
       }else{
         array<Row,3>E{};
         for(int l=s;l<L;l++){
           K x=z[l],y=xt(x),w=x^y;
           if(e==1){E[0][l]=x;E[1][l]=y;E[2][l]=w;}
           else if(e==2){E[0][l]=w;E[1][l]=x;E[2][l]=y;}
           else{E[0][l]=y;E[1][l]=w;E[2][l]=x;}
         }
         assert((E[0][s]>>(2*p)&3)==1);
         ix[k]=R.size();R.push_back(E);goto done;
       }
     }
     done:;
   }
   cout<<a<<" "<<b<<" "<<u<<" "<<v<<" "<<R.size()<<" "<<(n*(n-1)/2)<<endl;
 }
}
