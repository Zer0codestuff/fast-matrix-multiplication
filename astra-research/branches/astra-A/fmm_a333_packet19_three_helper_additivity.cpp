#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdint>
using U=uint64_t;
struct F{int id;std::array<U,3> q,z;};
int r2(U a,U b){return int(bool(a))+int(bool(b)&&b!=a);}
int r3(U a,U b,U c){return r2(a,b)+int(c&&c!=a&&c!=b&&c!=(a^b));}
U reduce(U a,U b){if(!b)return a;int j=__builtin_ctzll(b);return (a>>j&1)?a^b:a;}
int extra(F const&a){return int(bool(a.q[0]))+int(bool(a.q[1]))+int(bool(a.q[2]));}
bool batch2(F const&a,F const&b,F const*c=nullptr){
 bool kill=false,erase=false;int k0=0,k1=0;
 for(int k=0;k<3;k++){
    U v=c?reduce(a.q[k],c->q[k]):a.q[k],w=c?reduce(b.q[k],c->q[k]):b.q[k];
    int r=r2(v,w);if(r==2)kill=true;if(r&&r==r2(a.z[k],b.z[k]))erase=true;
    if(v)k0++;if(w)k1++;
 }
 // kill and erase modes must be distinct; rank2 itself implies erase in the same mode.
 if(!kill||!erase)return false;
 for(int k=0;k<3;k++){
    U v=c?reduce(a.q[k],c->q[k]):a.q[k],w=c?reduce(b.q[k],c->q[k]):b.q[k];
    if(r2(v,w)!=2)continue;
    for(int j=0;j<3;j++)if(j!=k){U x=c?reduce(a.q[j],c->q[j]):a.q[j],y=c?reduce(b.q[j],c->q[j]):b.q[j];int r=r2(x,y);if(r&&r==r2(a.z[j],b.z[j]))return true;}
 }
 return false;
}
int growth(F const&a,F const&b){int z=0;for(int k=0;k<3;k++)if(a.q[k]&&a.q[k]!=b.q[k])z++;return z;}
int growth2(F const&a,F const&b,F const&c){int z=0;for(int k=0;k<3;k++){U w=a.q[k],v=b.q[k],u=c.q[k];if(w&&w!=v&&w!=u&&w!=(v^u))z++;}return z;}
bool batch3(F const&a,F const&b,F const&c){
 for(int k=0;k<3;k++){
    if(r3(a.q[k],b.q[k],c.q[k])!=3)continue;
    for(int j=0;j<3;j++)if(j!=k){int r=r3(a.q[j],b.q[j],c.q[j]);if(r&&r==r3(a.z[j],b.z[j],c.z[j]))return true;}
 }
 return false;
}
int main(){
 int n;std::cin>>n;std::vector<F>A(n);std::vector<std::vector<int>>P(n,std::vector<int>(n));
 for(F &v:A){std::cin>>v.id;for(U &q:v.q)std::cin>>q;for(U &z:v.z)std::cin>>z;}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    auto const&a=A[i];auto const&b=A[j];
    if(batch2(a,b)||(extra(a)>=2&&growth(b,a)>=2)||(extra(b)>=2&&growth(a,b)>=2))P[i][j]=P[j][i]=1;
    else if((extra(a)<2&&growth(b,a)>=2)||(extra(b)<2&&growth(a,b)>=2))P[i][j]=P[j][i]=2;
 }
 std::array<uint64_t,7>counts{};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
    auto const&a=A[i];auto const&b=A[j];auto const&c=A[k];
    if(batch3(a,b,c)){++counts[0];continue;}
    std::array<int,3>case2{P[i][j],P[i][k],P[j][k]};std::array<int,3>g{growth2(c,a,b),growth2(b,a,c),growth2(a,b,c)};
    bool closed=false,single=false,dual=false;for(int p=0;p<3;p++)if(g[p]>=2){if(case2[p]==1)closed=true;else if(case2[p]==2)single=true;else dual=true;}
    if(closed){++counts[1];continue;}
    if((extra(a)>=2&&batch2(b,c,&a))||(extra(b)>=2&&batch2(a,c,&b))||(extra(c)>=2&&batch2(a,b,&c))){++counts[2];continue;}
    if((extra(a)<2&&batch2(b,c,&a))||(extra(b)<2&&batch2(a,c,&b))||(extra(c)<2&&batch2(a,b,&c)))single=true;
    if(single){++counts[3];continue;}
    if(dual){++counts[4];continue;}
    ++counts[5];std::cout<<"unresolved "<<a.id<<" "<<b.id<<" "<<c.id<<"\n";
 }
 std::cout<<"DONE";for(auto q:counts)std::cout<<" "<<q;std::cout<<"\n";
}
