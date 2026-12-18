#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdlib>
constexpr int MX=16;
using U=uint32_t;
struct T { U x=0,y=0; };
T flip(T a){return {a.y,a.x};}
T add(T a,T b) {
    U n=a.x|a.y,m=b.x|b.y;
    return {(a.x&~m)|(b.x&~n)|(a.y&b.y),(a.y&~m)|(b.y&~n)|(a.x&b.x)};
}
using M=std::array<T,MX>;
int m,n,d,cap;
std::vector<M> E;
std::array<std::array<T,MX>,MX> B;
std::array<uint64_t,MX> hist;
std::array<T,MX> C;
int how(T t,int j){return (t.x>>j&1) + 2*(t.y>>j&1);}
int rank_m(M a){
    int r=0;
    for(int j=0;j<n && r<m;j++){
        U z=U(1)<<j;int p=r;
        for(;p<m;p++) if((a[p].x|a[p].y)&z)break;
        if(p==m)continue;
        if(r==cap)return cap+1;
        std::swap(a[p],a[r]);
        if(a[r].y&z)a[r]=flip(a[r]);
        for(int i=r+1;i<m;i++) {
            if(a[i].x&z)a[i]=add(a[i],flip(a[r]));
            else if(a[i].y&z)a[i]=add(a[i],a[r]);
        }
        r++;
    }
    return r;
}
void insert(std::array<T,MX>& L,T z) {
    while(z.x|z.y){
        int j=__builtin_ctz(z.x|z.y);
        if(!(L[j].x|L[j].y)){ L[j]=(z.x>>j&1)?z:flip(z);return; }
        z=add(z,(z.x>>j&1)?flip(L[j]):L[j]);
    }
}
void dfs(int i,M const &A,T c){
    if(i==d){
        int r=rank_m(A);
        if(!r)std::abort();
        ++hist[r];
        if(r<=cap)insert(B[r],c);
        return;
    }
    dfs(i+1,A,c);
    M Q;
    for(int j=0;j<m;j++)Q[j]=add(A[j],E[i][j]);
    T v=c;v.x|=U(1)<<i;dfs(i+1,Q,v);
    for(int j=0;j<m;j++)Q[j]=add(Q[j],E[i][j]);
    v=c;v.y|=U(1)<<i;dfs(i+1,Q,v);
}
int dim(std::array<T,MX> const&V){int r=0;for(auto u:V)r+=(u.x|u.y)!=0;return r;}
int main(){
    int nC;std::cin>>m>>n>>d>>cap>>nC;
    if(std::max({m,n,d,cap+1,nC})>=MX||cap<1)return 1;
    for(int i=0;i<d;i++){
        M R;
        for(int j=0;j<m;j++)for(int k=0;k<n;k++){
            int a;std::cin>>a;
            if(a==1)R[j].x|=U(1)<<k;
            else if(a==2)R[j].y|=U(1)<<k;
            else if(a)return 2;
        }
        E.push_back(R);
    }
    for(int j=0;j<nC;j++)for(int k=0;k<d;k++){
        int a;std::cin>>a;
        if(a==1)C[j].x|=U(1)<<k;
        else if(a==2)C[j].y|=U(1)<<k;
        else if(a)return 2;
    }
    for(int i=0;i<d;i++)dfs(i+1,E[i],{U(1)<<i,0});
    std::array<T,MX> BU={};
    for(int r=1;r<=cap;r++){
        for(auto v:B[r])insert(BU,v);
        auto S=BU;
        for(int j=0;j<nC;j++)insert(S,C[j]);
        std::cout<<r<<" "<<hist[r]<<" "<<dim(BU)<<" "<<dim(S)-dim(BU)<<"\n";
    }
    std::cout<<"other "<<hist[cap+1]<<"\n";
}
