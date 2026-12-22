#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
using W=uint64_t;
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
            fill(X.begin(),X.end(),0);
            for(int i=0;i<n;++i){int j,k;cin>>j>>k;uint64_t z=uint64_t(1)<<(j&63);
                if(k==1) X[j>>6]|=z;}
            if(rank==target)continue;
            for(int r=0;r<l;++r){
                while(X[r]){
                    int j=(r<<6)+__builtin_ctzll(X[r]);
                    
                    auto b=B.data()+(size_t)j*l;
                    if(!P[j]){
                        P[j]=1;rank++;
                        for(int k=r;k<l;++k) b[k]=X[k];
                        r=l;break;
                    }
                    for(int k=r;k<l;++k) X[k]^=b[k];
                }
            }
        }
        cout<<d<<" "<<target<<" "<<rank<<" "<<rows<<endl;
        if(rank!=target)return 3;
    }
}
