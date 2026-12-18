#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
using U=uint64_t;
struct Slice{U mask;std::array<uint32_t,32> a;uint32_t t;int rank;};
int m,n,p,R;
int rk(std::vector<U>const&A){
 std::array<U,64>B{};int r=0;for(U u:A){while(u){int j=63-__builtin_clzll(u);if(!B[j]){B[j]=u;r++;break;}u^=B[j];}}return r;
}
int main(int argc,char**argv){
 int hcap=argc>1?std::atoi(argv[1]):10;std::cin>>m>>n>>p>>R;if(m>32||n>32||p>25||R>63)return 2;
 std::vector<std::vector<uint32_t>>A(p,std::vector<uint32_t>(m));std::vector<U>V(p);
 for(int l=0;l<p;l++){std::cin>>V[l];for(int i=0;i<m;i++)std::cin>>A[l][i];}
 std::vector<U>B(m,0);std::array<U,64>C{};std::array<U,33>count{};std::array<int,63>best{},witness{};best.fill(64);U S=0,all=0;
 std::vector<Slice>L;
 for(uint32_t q=1;q<(1u<<p);q++){
    int k=__builtin_ctz(q);S^=V[k];for(int i=0;i<m;i++)B[i]^=A[k][i];
    int h=__builtin_popcountll(S);if(h>hcap)continue;int rank=rk(B);Slice T{};T.t=q^(q>>1);T.mask=S;T.rank=rank;std::copy(B.begin(),B.end(),T.a.begin());L.push_back(T);
    if(rank==h){all|=S;for(U z=S;z;z&=z-1)C[__builtin_ctzll(z)]|=S;}
 }
 std::cout<<"slices "<<L.size()<<"\n";
 if(L.size()>13000)return 4;
 U trials0=0,counts=0;std::vector<U>X(m),Y(2*m);
 for(unsigned i=0;i<L.size();i++)for(unsigned j=i+1;j<L.size();j++){
     auto&a=L[i];auto&b=L[j];U Q=a.mask|b.mask;int h=__builtin_popcountll(Q);
     if(h>std::max(n,m))continue;
     // Once already covered, omit redundant witness pairs; omission does not affect closure.
     bool need=false;for(U u=Q;u;u&=u-1){int k=__builtin_ctzll(u);if(Q&~C[k]){need=true;break;}}
     if(!need)continue;++trials0;
     int l=-1;
     if(h<=m){for(int k=0;k<m;k++)X[k]=a.a[k]|(U(b.a[k])<<n);if(rk(X)==h)l=0;}
     if(l<0&&h<=n){for(int k=0;k<m;k++){Y[k]=a.a[k];Y[k+m]=b.a[k];}if(rk(Y)==h)l=1;}
     if(l<0)continue;++counts;all|=Q;
     for(U u=Q;u;u&=u-1)C[__builtin_ctzll(u)]|=Q;
     std::cout<<"pair "<<a.t<<" "<<b.t<<" "<<Q<<" "<<h<<" "<<l<<"\n";
 }
 std::cout<<"done "<<all<<" "<<trials0<<" "<<counts<<"\n";
 for(int i=0;i<R;i++)std::cout<<"slot "<<i<<" "<<C[i]<<"\n";
}
