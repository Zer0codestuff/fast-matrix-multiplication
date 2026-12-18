#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <iostream>
using I=uint64_t;
struct T{I x=0,y=0;};
T flip(T a){return {a.y,a.x};}
T add(T a,T b){I n=a.x|a.y,m=b.x|b.y;return {(a.x&~m)|(b.x&~n)|(a.y&b.y),(a.y&~m)|(b.y&~n)|(a.x&b.x)};}
T sc(T a,int c){return c==0?T{}:c==1?a:flip(a);}
T read(int q){T a;for(int i=0;i<q;i++){int x;std::cin>>x;if(x==1)a.x|=I(1)<<i;else if(x==2)a.y|=I(1)<<i;else if(x!=0)std::abort();}return a;}
int d,q,m,n;
T c,L[22],Q[22][22],U[22];
using W=std::array<uint8_t,22>;
std::vector<T> F;
std::vector<W> Y;
I total=0,sat=0;
T score(W const&w,int a,int b){
    T t;
    for(int i=a;i<b;i++)if(w[i]){
        t=add(t,sc(L[i],w[i]));
        for(int j=i;j<b;j++)if(w[j])t=add(t,sc(Q[i][j],(w[i]*w[j])%3));
    }
    return t;
}
void inner0(int j,W &w){
    if(j==d){F.push_back(score(w,m,d));Y.push_back(w);return;}
    for(int a=0;a<3;a++){w[j]=a;inner0(j+1,w);}
}
void inner(int j,int&b,T t,W const&w){
    if(j==d){
        T v=add(t,F[b]);++total;
        if(!(v.x|v.y)){
            ++sat;
            if(sat<=96 || (sat%4093==0 && sat<=196464)){
            for(int i=0;i<m;i++)std::cout<<int(w[i]);
            for(int i=m;i<d;i++)std::cout<<int(Y[b][i]);
            std::cout<<"\n";
            }
        }
        ++b;return;
    }
    inner(j+1,b,t,w);
    inner(j+1,b,add(t,U[j]),w);
    inner(j+1,b,add(t,flip(U[j])),w);
}
void outer(int j,W&w){
    if(j==m){
        for(int i=m;i<d;i++){
            U[i]={};for(int a=0;a<m;a++)U[i]=add(U[i],sc(Q[a][i],w[a]));
        }
        int k=0;inner(m,k,add(c,score(w,0,m)),w);
        return;
    }
    for(int a=0;a<3;a++){w[j]=a;outer(j+1,w);}
}
int main(){
    std::cin>>d>>q>>m;n=d-m;
    if(d>20||m<1||n<1||q>64)return 1;
    c=read(q);
    for(int i=0;i<d;i++)L[i]=read(q);
    for(int i=0;i<d;i++)for(int j=i;j<d;j++)Q[i][j]=read(q);
    W w{};inner0(m,w);outer(0,w);
    std::cout<<"total "<<total<<" "<<sat<<"\n";
}
