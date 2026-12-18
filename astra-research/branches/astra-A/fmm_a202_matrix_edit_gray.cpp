#include <array>
#include <iostream>
#include <vector>
#include <cstdint>
using U=__uint128_t;
U rd(std::string s){U x=0;for(char c:s)x=(x<<4)+(c>='a'?c-'a'+10:c-'0');return x;}
int rank(U w,int a,int b){std::array<unsigned,32>B{};unsigned m=(1<<b)-1;int r=0;
 for(int i=0;i<a;i++){unsigned x=(w>>(i*b))&m;while(x){int h=31-__builtin_clz(x);if(!B[h]){B[h]=x;++r;break;}x^=B[h];}}return r;
}
int main(){ int cases;std::cin>>cases;
 for(int f=0;f<cases;f++){
 int a,b,n;std::string z;std::cin>>a>>b>>n>>z;if(a*b>128||b>31||n>18)return 2;
 U x=rd(z);std::vector<U>V(n);for(U&w:V){std::cin>>z;w=rd(z);}int r0=rank(x,a,b),best=r0,n0=1,wit=0;std::array<int,32>H{};H[r0]++;
 for(unsigned q=1;q<(1u<<n);q++){x^=V[__builtin_ctz(q)];int r=rank(x,a,b);++H[r];if(r<best){best=r;n0=1;wit=q^(q>>1);}else if(r==best)n0++;}
 std::cout<<r0<<" "<<best<<" "<<n0<<" "<<wit;for(int r=0;r<=std::min(a,b);r++)std::cout<<" "<<H[r];std::cout<<"\n";
 }
}
