#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
using U=uint64_t;
int main(){
 int m,n,p,R;std::cin>>m>>n>>p>>R;if(m>32||n>32||p>25||R>63)return 2;
 std::vector<std::vector<uint32_t>>A(p,std::vector<uint32_t>(m));std::vector<U>V(p);
 for(int l=0;l<p;l++){std::cin>>V[l];for(int i=0;i<m;i++)std::cin>>A[l][i];}
 std::vector<uint32_t>B(m,0);std::array<U,64>C{};std::array<U,33>count{};std::array<int,63>best{},witness{};best.fill(64);U S=0,all=0;
 for(uint32_t q=1;q<(1u<<p);q++){
    int k=__builtin_ctz(q);S^=V[k];for(int i=0;i<m;i++)B[i]^=A[k][i];
    int h=__builtin_popcountll(S);std::array<uint32_t,32>P{};int r=0;
    for(auto x:B){while(x){int j=31-__builtin_clz(x);if(!P[j]){P[j]=x;r++;break;}x^=P[j];}}
    if(r>h)return 3;
    if(r>0)std::cout<<(q^(q>>1))<<" "<<S<<" "<<r<<"\n";
    for(U z=S;z;z&=z-1){int i=__builtin_ctzll(z);if(h-r<best[i]){best[i]=h-r;witness[i]=q^(q>>1);}}
    if(r==h){
       ++count[h];all|=S;for(U z=S;z;z&=z-1)C[__builtin_ctzll(z)]|=S;
       //std::cout<<"tight "<<(q^(q>>1))<<" "<<S<<" "<<r<<"\n";
    }
 }
 return 0;
 std::cout<<"done "<<all<<"\n";
 for(int i=0;i<R;i++)std::cout<<"slot "<<i<<" "<<C[i]<<" "<<best[i]<<" "<<witness[i]<<"\n";
 for(int i=0;i<=m;i++)if(count[i])std::cout<<"count "<<i<<" "<<count[i]<<"\n";
}
