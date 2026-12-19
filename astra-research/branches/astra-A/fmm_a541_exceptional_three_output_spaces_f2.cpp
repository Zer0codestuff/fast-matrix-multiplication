#include <array>
#include <cassert>
#include <iostream>
#include <unordered_set>
#include <vector>
using U=uint32_t;
U trans(U a){U r=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(a>>(3*i+j)&1)r|=1u<<(3*j+i);return r;}
U ev(U a,U v){U x=0;for(int i=0;i<3;i++)x|=(__builtin_popcount((a>>(3*i))&v)&1)<<i;return x;}
bool indep(U a,U b,U c){return a&&b&&c&&a!=b&&a!=c&&b!=c&&(a^b^c);}
bool exc(std::array<U,3>const&A){
 for(U x=1;x<8;x++)if(indep(ev(A[0],x),ev(A[1],x),ev(A[2],x)))return false;
 auto B=A;for(auto&u:B)u=trans(u);
 for(U x=1;x<8;x++)if(indep(ev(B[0],x),ev(B[1],x),ev(B[2],x)))return false;
 return true;
}
U canonical(std::array<U,3>A){
 std::array<U,9>B{};for(U x:A){for(int j=8;j>=0;j--)if(x>>j&1){if(!B[j]){B[j]=x;break;}x^=B[j];}}
 for(int j=0;j<9;j++)if(B[j])for(int i=j+1;i<9;i++)if(B[i]>>j&1)B[i]^=B[j];
 U x=0;int n=0;for(auto b:B)if(b){x|=b<<(9*n++);}assert(n==3);return x;
}
std::array<U,3> unpack(U x){return {x&511,(x>>9)&511,(x>>18)&511};}
int main(){
 std::unordered_set<U> E;uint64_t total=0;for(int i=0;i<9;i++)for(int j=i+1;j<9;j++)for(int k=j+1;k<9;k++){
  std::array<int,3>P={i,j,k};std::vector<std::pair<int,int>>Q;for(int a=0;a<3;a++)for(int b=0;b<P[a];b++)if(b!=i&&b!=j&&b!=k)Q.emplace_back(a,b);
  for(U w=0;w<(1u<<Q.size());w++){std::array<U,3>A={1u<<i,1u<<j,1u<<k};for(unsigned p=0;p<Q.size();p++)if(w>>p&1){auto [a,b]=Q[p];A[a]|=1u<<b;}++total;if(exc(A)){E.insert(canonical(A));}}
 }
 auto totalE=E.size();int n=0;uint64_t ct=0;while(!E.empty()){
  U x=*E.begin();for(auto y:E)if(y<x)x=y;std::vector<U>V={x};E.erase(x);for(unsigned i0=0;i0<V.size();i0++){
   auto A=unpack(V[i0]);auto add=[&](std::array<U,3>const&B){U y=canonical(B);auto t=E.find(y);if(t!=E.end()){assert(exc(B));V.push_back(y);E.erase(t);}};
   auto B=A;for(auto&y:B)y=trans(y);add(B);
   for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b){
    B=A;for(auto&y:B)y^=((y>>(3*a))&7)<<(3*b);add(B);
    B=A;for(auto&y:B)for(int j=0;j<3;j++)if(y>>(3*j+a)&1)y^=1u<<(3*j+b);add(B);
   }
  }
  auto A=unpack(x);std::cout<<"ORBIT "<<A[0]<<" "<<A[1]<<" "<<A[2]<<" "<<V.size()<<"\n";ct+=V.size();n++;
 }
 assert(ct==totalE);std::cout<<"DONE "<<total<<" "<<totalE<<" "<<n<<"\n";
}
