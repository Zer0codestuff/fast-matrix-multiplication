#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
// Sparse exact rank over a prime field, for a coordinate Jacobian.
constexpr int D=36,N=D*D*D;
using V=std::vector<std::pair<int,int>>;
using Trip=std::array<V,3>;
struct Record{int l,h,z;V v;};
int mod(int a,int p){a%=p;return a<0?a+p:a;}
V sub(const V&a,const V&b,int t,int p){
    V c;c.reserve(a.size()+b.size());size_t i=0,j=0;
    while(i<a.size()||j<b.size()){
        if(j==b.size()||(i<a.size()&&a[i].first<b[j].first)){c.push_back(a[i++]);continue;}
        if(i==a.size()||b[j].first<a[i].first){c.emplace_back(b[j].first,p-(t*b[j].second)%p);++j;continue;}
        int z=mod(a[i].second-t*b[j].second,p);
        if(z)c.emplace_back(a[i].first,z);++i;++j;
    }
    return c;
}
int main(int argc,char**argv){
    int r,p,mask;std::cin>>r>>p>>mask;
    std::vector<int>inv(p);
    for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
    for(int i=1;i<p;i++)if(!inv[i])return 2;
    std::vector<Trip>T(r);std::vector<Record>C;
    for(auto& t:T)for(auto& u:t){int q;std::cin>>q;while(q--){int i,v;std::cin>>i>>v;u.emplace_back(i,mod(v,p));}}
    std::array<int,3>k{D*D,D,1};std::vector<int> freq(N);
    for(int i=0;i<r;i++)for(int h=0;h<3;h++)if(mask>>h&1){
        int a=(h+1)%3,b=(h+2)%3;
        for(int j=0;j<D;j++){
            if(h&&j==T[i][h][0].first)continue;
            Record x{i,h,j,{}};
            for(auto [u,q]:T[i][a])for(auto [v,t]:T[i][b]){
                int z=k[h]*j+k[a]*u+k[b]*v;
                if(q&&t){x.v.emplace_back(z,q*t%p);freq[z]++;}
            }
            C.push_back(std::move(x));
        }
    }
    std::vector<int>J(N),I(N);
    std::iota(J.begin(),J.end(),0);
    std::stable_sort(J.begin(),J.end(),[&](int a,int b){return freq[a]<freq[b];});
    for(int i=0;i<N;i++)I[J[i]]=i;
    for(auto& x:C){for(auto& [a,b]:x.v)a=I[a];std::sort(x.v.begin(),x.v.end());}
    std::stable_sort(C.begin(),C.end(),[](auto&a,auto&b){return a.v.size()<b.v.size();});
    std::vector<V>B(N),H(C.size());
    std::vector<int>owner(N,-1),normal(C.size());
    uint64_t count=0,steps=0,maxv=0;int rank=0,d=0;
    for(auto& x:C){
        const int col=d;
        auto v=std::move(x.v);
        while(!v.empty()){
            auto [i,c]=v[0];auto& u=B[i];
            maxv=std::max(maxv,uint64_t(v.size()));
            if(u.empty()){
                for(auto& z:v)z.second=z.second*inv[c]%p;
                u=std::move(v);owner[i]=col;normal[col]=c;++rank;count+=u.size();break;
            }
            H[col].emplace_back(owner[i],c);v=sub(v,u,c,p);++steps;
        }
        ++d;
        if(argc>1&&d%1000==0)std::cerr<<"STEP "<<d<<" "<<rank<<" "<<count<<" "<<steps<<" "<<maxv<<"\n";
    }
    int q;if(!(std::cin>>q))return 3;
    while(q--){
        int m;std::cin>>m;V v,out0;
        while(m--){int i,b;std::cin>>i>>b;if(mod(b,p))v.emplace_back(I[i],mod(b,p));}
        std::sort(v.begin(),v.end());std::vector<int>L(C.size()),O(C.size());
        while(!v.empty()){
            auto [i,c]=v[0];auto& u=B[i];
            if(u.empty()){out0.emplace_back(J[i],c);v.erase(v.begin());}
            else{v=sub(v,u,c,p);L[owner[i]]=mod(L[owner[i]]+c,p);}
        }
        for(int j=C.size()-1;j>=0;j--)if(L[j]){
            if(!normal[j])return 4;
            int k=L[j]*inv[normal[j]]%p;O[j]=mod(O[j]+k,p);
            for(auto [i,b]:H[j])L[i]=mod(L[i]-k*b,p);
        }
        std::cout<<"RES";for(auto [i,v]:out0)std::cout<<" "<<i<<" "<<v;std::cout<<"\n";
        std::cout<<"SOL";for(size_t j=0;j<C.size();j++)if(O[j])
            std::cout<<" "<<C[j].l<<" "<<C[j].h<<" "<<C[j].z<<" "<<O[j];std::cout<<"\n";
    }
    std::cout<<"RANK "<<r<<" "<<p<<" "<<mask<<" "<<C.size()<<" "<<rank<<" "<<C.size()-rank<<" "<<count<<" "<<steps<<" "<<maxv<<"\n";
}
