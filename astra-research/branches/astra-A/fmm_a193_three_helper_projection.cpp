#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
using U=uint64_t;
struct H{int id;std::array<U,3>a,q;};
inline bool span2(U a,U b,U c){return a==0||a==b||a==c||a==(b^c);}
int rank(const std::array<U,3>&a,int n){
 if(!n)return 0;
 if(n==1)return a[0]!=0;
 if(n==2)return (a[0]?1:0)+(!span2(a[1],a[0],0)?1:0);
 int z=rank(a,2);return z+(!span2(a[2],a[0],a[1])?1:0);
}
bool pairind(const H&A,const H&B,const H&C,int j,int k){
 U a=A.a[j],b=A.a[k],c=B.a[j],d=B.a[k],e=C.a[j],f=C.a[k];
 if((a==c&&b==d)||(a==e&&b==f)||(c==e&&d==f))return false;
 if(a==c)return !(e==a&&f==(b^d));
 if(b==d)return !(f==b&&e==(a^c));
 return true;
}
int main(){
 int n;std::cin>>n;std::vector<H>V(n);for(auto&x:V)std::cin>>x.id>>x.a[0]>>x.a[1]>>x.a[2]>>x.q[0]>>x.q[1]>>x.q[2];
 uint64_t peel=0,mixed=0,open=0;std::vector<std::array<int,3>>U0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int l=j+1;l<n;l++){
    const H&A=V[i],&B=V[j],&C=V[l];std::array<const H*,3>J={&A,&B,&C};
    bool ok=false;
    for(int u=0;u<3;u++){
       int v=(u+1)%3,w=(u+2)%3,h=0;
       for(int k=0;k<3;k++)h+=!span2(J[u]->q[k],J[v]->q[k],J[w]->q[k]);
       if(h>=2){ok=true;break;}
    }
    if(ok){++peel;continue;}
    for(int k=0;k<3;k++){
       int j=(k+1)%3,l=(k+2)%3;
       if(rank({A.q[k],B.q[k],C.q[k]},3)<3 || !pairind(A,B,C,j,l))continue;
       for(int b=0;b<8;b++){
          std::array<U,3>X{},Y{},W{},Z{};int h=0,g=0;
          for(int i=0;i<3;i++)if((b>>i)&1){X[h]=J[i]->a[j];Y[h++]=J[i]->q[j];}
                               else {W[g]=J[i]->a[l];Z[g++]=J[i]->q[l];}
          if(rank(X,h)==rank(Y,h)&&rank(W,g)==rank(Z,g)){ok=true;break;}
       }
       if(ok)break;
    }
    if(ok){++mixed;continue;}
    ++open;U0.push_back({A.id,B.id,C.id});
 }
 std::cout<<peel<<" "<<mixed<<" "<<open<<"\n";
 for(auto&u:U0)std::cout<<u[0]<<" "<<u[1]<<" "<<u[2]<<"\n";
}
