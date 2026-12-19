#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <functional>
#include <cstdint>
using U=uint64_t;
struct Basis{
 std::array<U,64>b{};int r=0;
 U reduce(U x)const{while(x){int h=63-__builtin_clzll(x);if(!b[h])break;x^=b[h];}return x;}
 bool add(U x){x=reduce(x);if(!x)return false;b[63-__builtin_clzll(x)]=x;++r;return true;}
};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
U tran(U x,int m,int n){U y=0;for(int i=0;i<m;i++)for(int j=0;j<n;j++)if(x>>(i*n+j)&1)y|=U(1)<<(j*m+i);return y;}
int main(){
 int m,n,r,side,k;std::cin>>m>>n>>r>>side>>k;std::vector<U>S(r);for(auto&x:S)std::cin>>x;
 if(side){for(auto&x:S)x=tran(x,m,n);std::swap(m,n);}
 std::vector<std::vector<U>>cand(1<<m);int d=m-k;std::vector<U>D;
 for(int x=1;x<(1<<d);x++)for(int y=1;y<(1<<n);y++)D.push_back(flat(x,y,n));
 unsigned long long tested=0,passed=0;std::array<uint64_t,24>rh{},diff{},og{};
 std::vector<int>P;
 auto visit=[&](){
    std::vector<std::pair<int,int>>opts;std::vector<int>notpivot;
    int pm=0;for(int i:P)pm|=1<<i;
    for(int q=0;q<m;q++)if(!(pm>>q&1))notpivot.push_back(q);
    for(int i=0;i<k;i++)for(int j:notpivot)if(j>P[i])opts.push_back({i,j});
    for(unsigned u=0;u<(1u<<opts.size());u++){
       ++tested;std::array<int,10>B{},im{};
       for(int i=0;i<k;i++)B[i]=1<<P[i];
       for(unsigned t=0;t<opts.size();t++)if(u>>t&1)B[opts[t].first]^=1<<opts[t].second;
       for(int i=0;i<m;i++){
          int x=1<<i;for(int j=0;j<k;j++)if(x>>P[j]&1)x^=B[j];
          for(int j=0;j<d;j++)im[i]|=((x>>notpivot[j])&1)<<j;
       }
       Basis F;for(U x:S){U v=0;for(int i=0;i<m;i++,x>>=n){int w=x&((1<<n)-1);if(w)v^=flat(im[i],w,n);}F.add(v);}
       Basis T;int e=0;
       for(U y:D)if(!F.reduce(y)){T.add(y);e++;if(T.r==F.r)break;}
       ++rh[F.r];++diff[F.r-T.r];
       if(T.r!=F.r)continue;
       ++passed;++og[F.r];
       std::cout<<"E "<<F.r<<" "<<e;for(int j=0;j<k;j++)std::cout<<" "<<B[j];std::cout<<"\n";
    }
 };
 std::function<void(int)>rec=[&](int t){if((int)P.size()==k){visit();return;}for(int i=t;i<=m-(k-P.size());i++){P.push_back(i);rec(i+1);P.pop_back();}};
 rec(0);
 std::cout<<"DONE "<<side<<" "<<k<<" "<<tested<<" "<<passed<<"\n";
 for(unsigned i=0;i<rh.size();i++)if(rh[i]||diff[i]||og[i])std::cout<<"hist "<<i<<" "<<rh[i]<<" "<<diff[i]<<" "<<og[i]<<"\n";
}
