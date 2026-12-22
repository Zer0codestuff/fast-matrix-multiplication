#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
struct W {uint64_t one,two;};
static inline W tri_add(W a,W b) {
    uint64_t z=~(a.one|a.two),v=~(b.one|b.two);
    return {(a.one&v)|(z&b.one)|(a.two&b.two),
            (a.two&v)|(z&b.two)|(a.one&b.one)};
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int d,target;
    while(cin>>d>>target){
        int l=(d+63)>>6;
        vector<W> B((size_t)d*l),X(l);
        vector<unsigned char> P(d);
        int n,rank=0,rows=0;
        while(cin>>n&&n>=0) {
            rows++;
            fill(X.begin(),X.end(),W{0,0});
            for(int i=0;i<n;++i){int j,k;cin>>j>>k;uint64_t z=uint64_t(1)<<(j&63);
                if(k==1) X[j>>6].one|=z; else if(k==2) X[j>>6].two|=z;}
            if(rank==target)continue;
            for(int r=0;r<l;++r){
                while(X[r].one|X[r].two){
                    int j=(r<<6)+__builtin_ctzll(X[r].one|X[r].two);
                    bool two=(X[r].two>>(j&63))&1;
                    auto b=B.data()+(size_t)j*l;
                    if(!P[j]){
                        P[j]=1;rank++;
                        for(int k=r;k<l;++k) b[k]=two?W{X[k].two,X[k].one}:X[k];
                        r=l;break;
                    }
                    if(two)for(int k=r;k<l;++k) X[k]=tri_add(X[k],b[k]);
                    else for(int k=r;k<l;++k) X[k]=tri_add(X[k],W{b[k].two,b[k].one});
                }
            }
        }
        cout<<d<<" "<<target<<" "<<rank<<" "<<rows<<endl;
        if(rank!=target)return 3;
    }
}
