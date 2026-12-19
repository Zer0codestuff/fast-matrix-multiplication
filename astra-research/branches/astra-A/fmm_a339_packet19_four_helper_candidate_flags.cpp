#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <chrono>
using U=uint64_t;
struct F{int id;std::array<U,3> q,z;};
bool ind3(U a,U b,U c){return a&&b&&c&&a!=b&&a!=c&&b!=c&&(a^b)!=c;}
bool ind4(U a,U b,U c,U d){return ind3(a,b,c)&&d&&d!=a&&d!=b&&d!=c&&d!=(a^b)&&d!=(a^c)&&d!=(b^c)&&d!=(a^b^c);}
using LS=std::array<F const*,4>;
struct E{std::array<U,4>B{};std::array<int,4>P{};int r=0;U red(U x)const{for(int j=0;j<r;j++)if(x>>P[j]&1)x^=B[j];return x;}bool add(U x){x=red(x);if(!x)return false;P[r]=__builtin_ctzll(x);B[r++]=x;return true;}};
bool addable(LS const &L,int bits, int old){
 int t=__builtin_popcount((unsigned)bits);std::array<int,3>rr{},rq{};
 for(int k=0;k<3;k++){
    E U,V,W;for(int j=0;j<4;j++)if(old>>j&1)U.add(L[j]->q[k]);
    for(int j=0;j<4;j++)if(bits>>j&1){V.add(U.red(L[j]->q[k]));W.add(L[j]->z[k]);}
    rq[k]=V.r;rr[k]=W.r;
 }
 for(int i=0;i<3;i++)if(rq[i]==t)for(int j=0;j<3;j++)if(j!=i&&rq[j]&&rq[j]==rr[j])return true;
 return false;
}
bool pair_exception(int i,int j){return (i==297&&j==302)||(i==302&&j==297);}
bool triple_exception(int i,int j,int k){
 if(pair_exception(i,j)||pair_exception(i,k)||pair_exception(j,k))return true;
 std::array<int,3> s{i,j,k};std::sort(s.begin(),s.end());
 return s==std::array<int,3>{297,300,310}||s==std::array<int,3>{300,302,310};
}
int main(int argc,char**argv){
 int n;std::cin>>n;std::vector<F>A(n);
 for(F &v:A){std::cin>>v.id;for(U &q:v.q)std::cin>>q;for(U &z:v.z)std::cin>>z;}
 std::array<uint64_t,7>C{};uint64_t tests=0;int upto=0;auto t0=std::chrono::steady_clock::now();double cap=argc>=2?std::stod(argv[1]):40;bool complete=true;
 for(int i=0;i<n;i++){
    if(std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()>cap){complete=false;break;}++upto;
    for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){
       ++tests;auto const&a=A[i];auto const&b=A[j];auto const&c=A[k];auto const&d=A[l];int U0=ind4(a.q[0],b.q[0],c.q[0],d.q[0]);int V0=ind4(a.q[1],b.q[1],c.q[1],d.q[1]);
       if(U0+V0>=2||((U0||V0)&&ind4(a.q[2],b.q[2],c.q[2],d.q[2]))){++C[0];continue;}
       LS X{&a,&b,&c,&d};
       if(addable(X,15,0)){++C[1];continue;}
       bool ok=false,cond=false;
       for(int x=0;x<4;x++){
          int y=(x+1)%4,z=(x+2)%4,t=(x+3)%4;
          if(addable(X,1<<x,15^(1<<x))){if(triple_exception(X[y]->id,X[z]->id,X[t]->id))cond=true;else ok=true;}
          if(addable(X,15^(1<<x),1<<x))ok=true;
       }
       for(int x=0;x<4&&!ok;x++)for(int y=x+1;y<4&&!ok;y++){
          if(addable(X,15^(1<<x)^(1<<y),(1<<x)|(1<<y))){if(pair_exception(X[x]->id,X[y]->id))cond=true;else ok=true;}
       }
       if(ok){++C[2];continue;}
       if(cond){++C[3];continue;}
       ++C[4];if(C[4]<=100)std::cout<<"unresolved "<<a.id<<" "<<b.id<<" "<<c.id<<" "<<d.id<<"\n";
    }
 }
 std::cout<<"DONE "<<complete<<" "<<upto<<" "<<tests;for(U q:C)std::cout<<" "<<q;std::cout<<"\n";
}
