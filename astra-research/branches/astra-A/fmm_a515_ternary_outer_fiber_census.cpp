#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint64_t;
U h0(U z){z^=z>>30;z*=0xbf58476d1ce4e5b9ull;z^=z>>27;z*=0x94d049bb133111ebull;return z^(z>>31);}
struct P{U a=0,b=0;bool operator==(P const&o)const{return a==o.a&&b==o.b;}};
struct Hash{size_t operator()(P const&p)const{return h0(p.a)^h0(p.b+0x831db3746713full);}};
P addp(P x,P y){U a0=~(x.a|x.b),b0=~(y.a|y.b);return {(a0&y.a)|(x.a&b0)|(x.b&y.b),(a0&y.b)|(x.b&b0)|(x.a&y.a)};}
struct Q{std::array<U,9>a{},b{};};
Q add(Q const&x,Q const&y,bool minus=false){Q R;for(int j=0;j<9;j++){U a=x.a[j],b=x.b[j],c=minus?y.b[j]:y.a[j],d=minus?y.a[j]:y.b[j],e=~(a|b),f=~(c|d);R.a[j]=(e&c)|(a&f)|(b&d);R.b[j]=(e&d)|(b&f)|(a&c);}return R;}
int high(Q const&x){for(int j=8;j>=0;j--){U k=x.a[j]|x.b[j];if(k)return 64*j+63-__builtin_clzll(k);}return -1;}
bool two(Q const&x,int j){return (x.b[j/64]>>(j%64))&1;}
int main(){
 int n;std::cin>>n;assert(n==576);std::array<std::array<Q,9>,64>H;for(auto&r:H)for(auto&q:r)for(int j=0;j<n;j++){unsigned x;std::cin>>x;assert(x<3);if(x==1)q.a[j/64]|=1ull<<(j%64);if(x==2)q.b[j/64]|=1ull<<(j%64);}
 std::array<Q,576>B;std::array<P,576>C;std::array<int,576>when{};std::unordered_map<P,int,Hash>out;uint64_t mass=0;int t=0;std::array<int,65>hist{};
 for(int x=1;x<19683;x++){
  std::array<int,9>z{};int b=x,y=-1;for(int i=0;i<9;i++){z[i]=b%3;b/=3;if(y<0&&z[i])y=z[i];}if(y!=1)continue;++t;std::vector<P>K;
  for(int j=0;j<64;j++){
   Q q{};P p{1ull<<j,0};for(int c=0;c<9;c++)if(z[c])q=add(q,H[j][c],z[c]==2);
   int k=high(q);while(k>=0){
    if(when[k]!=t){if(two(q,k)){std::swap(q.a,q.b);std::swap(p.a,p.b);}B[k]=q;C[k]=p;when[k]=t;break;}
    bool s=two(q,k);q=add(q,B[k],!s);P c=C[k];if(!s)std::swap(c.a,c.b);p=addp(p,c);k=high(q);
   }if(k<0)K.push_back(p);
  }
  hist[K.size()]++;assert(K.size()<13);std::vector<P>V={P{}};for(auto p:K){auto n=V.size();P q{p.b,p.a};for(unsigned k=0;k<n;k++){V.push_back(addp(V[k],p));V.push_back(addp(V[k],q));}}
  mass+=V.size();assert(mass<40000000);for(auto p:V){U S=p.a|p.b;if(S&&(p.a&(S&-S)))out[p]++;}
 }
 std::cout<<"META "<<t<<" "<<mass<<" "<<out.size()<<"\n";for(int i=0;i<65;i++)if(hist[i])std::cout<<"DIM "<<i<<" "<<hist[i]<<"\n";for(auto const&[p,c]:out)std::cout<<"P "<<p.a<<" "<<p.b<<" "<<c<<"\n";
}
