#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
struct B{std::array<U,64>A{};unsigned n=0;void add(U x){for(;x;){int j=63-__builtin_clzll(x);if(A[j])x^=A[j];else{A[j]=x;n++;return;}}}};
struct T{std::array<U,3>x;int group;};std::vector<T>S;std::vector<int>sel;int k,N,L,helper,maxout;uint64_t cnt=0,emit=0;std::array<uint64_t,512>H{};
void check(std::array<B,3>const&X){
 cnt++;if(X[0].n>=k||X[1].n>=k||X[2].n>=k)return;int core=S[sel[0]].group;bool same=core>=0&&core<=1;
 for(auto i:sel)if(S[i].group!=core)same=false;if(same)return;
 H[64*X[0].n+8*X[1].n+X[2].n]++;if(emit>=maxout)return;emit++;
 std::cout<<"P "<<X[0].n<<" "<<X[1].n<<" "<<X[2].n;for(auto i:sel)std::cout<<" "<<i;std::cout<<"\n";
}
void rec(int p,int left,std::array<B,3> const&X){
 if(!left){if(!helper){check(X);return;}for(int i=L;i<N;i++){auto Y=X;for(int a=0;a<3;a++)Y[a].add(S[i].x[a]);sel.push_back(i);check(Y);sel.pop_back();}return;}
 for(int i=p;i<=L-left;i++){auto Y=X;for(int j=0;j<3;j++)Y[j].add(S[i].x[j]);sel.push_back(i);rec(i+1,left-1,Y);sel.pop_back();}
}
int main(){std::cin>>N>>L>>k>>helper>>maxout;assert(N<400&&L<=N&&k>=3&&k<=7);S.resize(N);for(auto&t:S){for(auto&x:t.x)std::cin>>x;std::cin>>t.group;}rec(0,k-helper,{});std::cout<<"DONE "<<cnt<<" "<<emit<<"\n";for(int j=0;j<512;j++)if(H[j])std::cout<<"H "<<j/64<<" "<<j/8%8<<" "<<j%8<<" "<<H[j]<<"\n";}
