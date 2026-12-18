#include <array>
#include <vector>
#include <iostream>
#include <unordered_map>
#include <cstdint>
using U=uint64_t;
using Mask=std::array<U,5>;
struct H{int id;std::array<U,3>a,q;};
Mask uni(Mask a,const Mask& b){for(int i=0;i<5;i++)a[i]|=b[i];return a;}
Mask pairscore(Mask a,Mask b,Mask c){Mask d{};for(int i=0;i<5;i++)d[i]=(a[i]&b[i])|(b[i]&c[i])|(a[i]&c[i]);return d;}
bool span3(U x,U a,U b,U c){return !x||x==a||x==b||x==c||x==(a^b)||x==(a^c)||x==(b^c)||x==(a^b^c);}
int main(){
 int n;std::cin>>n;if(n>320)return 2;std::vector<H>V(n);for(auto&x:V)std::cin>>x.id>>x.a[0]>>x.a[1]>>x.a[2]>>x.q[0]>>x.q[1]>>x.q[2];
 std::array<std::unordered_map<U,Mask>,3>M;for(int k=0;k<3;k++)for(int i=0;i<n;i++)M[k][V[i].q[k]][i/64]|=U(1)<<(i%64);
 auto mask=[&](int k,U q){auto p=M[k].find(q);return p==M[k].end()?Mask{}:p->second;};
 std::vector<std::array<Mask,3>>pairs(size_t(n)*n);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=0;k<3;k++){
    U a=V[i].q[k],b=V[j].q[k];pairs[size_t(i)*n+j][k]=uni(uni(mask(k,0),mask(k,a)),uni(mask(k,b),mask(k,a^b)));
 }
 uint64_t possible=0,cores=0;std::vector<std::array<int,4>>out;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int l=j+1;l+1<n;l++){
     std::array<Mask,3>P=pairs[size_t(i)*n+j];
     for(int k=0;k<3;k++){
        U a=V[i].q[k],b=V[j].q[k],c=V[l].q[k];
        P[k]=uni(P[k],uni(uni(mask(k,c),mask(k,a^c)),uni(mask(k,b^c),mask(k,a^b^c))));
     }
     Mask Q=pairscore(P[0],P[1],P[2]);unsigned r=l+1;
     for(unsigned k=r/64;k<5;k++){
         U w=Q[k];if(k==r/64)w&=(~U(0)<<(r%64));
         while(w){unsigned b=__builtin_ctzll(w),z=64*k+b;w^=U(1)<<b;if(z>=unsigned(n))continue;++possible;
             std::array<int,4>J={i,j,l,int(z)};bool ok=true;
             for(int h=0;h<3;h++){
                 int c=0;for(int m=0;m<3;m++)c+=span3(V[J[h]].q[m],V[J[(h+1)%4]].q[m],V[J[(h+2)%4]].q[m],V[J[(h+3)%4]].q[m]);
                 if(c<2){ok=false;break;}
             }
             if(ok){++cores;out.push_back({V[i].id,V[j].id,V[l].id,V[z].id});}
         }
     }
 }
 std::cout<<possible<<" "<<cores<<"\n";
 for(auto&z:out)std::cout<<z[0]<<" "<<z[1]<<" "<<z[2]<<" "<<z[3]<<"\n";
}
