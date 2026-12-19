#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;using I=long long;using U=uint32_t;
int mod(I n,int p){int x=n%p;return x<0?x+p:x;}
int inv(int n,int p){I x=n,y=1;for(int e=p-2;e;e>>=1,x=x*x%p)if(e&1)y=y*x%p;return int(y);}
int rk(array<vector<I>,4>a,int p){int n=0;for(int i=0;i<4;i++)for(I &z:a[i])z=mod(z,p);
for(int j=0;j<int(a[0].size())&&n<4;j++){int t=n;while(t<4&&!a[t][j])t++;if(t==4)continue;swap(a[n],a[t]);int iv=inv(a[n][j],p);
for(int h=n+1;h<4;h++)if(a[h][j]){I l=a[h][j]*iv%p;for(int k=j;k<int(a[n].size());k++)a[h][k]=mod(a[h][k]-l*a[n][k],p);}n++;}return n;}
using D=array<U,6>;using Pair=array<D,2>;
inline bool nz(const D&a,const D&b,int p){uint64_t t=0;for(int k=0;k<6;k++){t+=uint64_t(a[k])*b[k];if(k==2)t=(t&2147483647ULL)+(t>>31);}return ((t&2147483647ULL)+(t>>31))%2147483647ULL;}
int main(int argc,char**argv){ifstream in(argc>1?argv[1]:"four.in");int n;in>>n;if(n!=287)return 2;vector<vector<I>> raw(n,vector<I>(67)),obs(n,vector<I>(4));for(int i=0;i<n;i++){for(I&x:raw[i])in>>x;for(I&x:obs[i])in>>x;}
 const array<int,2> ps{2147483647,2147483647};for(int p:ps)for(int q=2;I(q)*q<=p;q++)if(p%q==0)return 5;
 vector<Pair>L(n*n),R(n*n);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int r=0;r<2;r++){int p=ps[r],t=0;D tmp;
 for(int k=0;k<4;k++)for(int l=k+1;l<4;l++)tmp[t++]=mod(I(mod(obs[i][k],p))*mod(obs[j][l],p)-I(mod(obs[i][l],p))*mod(obs[j][k],p),p);
 L[i*n+j][r]=tmp;for(int k=0;k<6;k++)R[i*n+j][r][k]=(k==1||k==4)?mod(-I(tmp[5-k]),p):tmp[5-k];}
 uint64_t all=0,rerank=0,prime2=0;array<uint64_t,5> bins{};
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){const auto &x=L[a*n+b];for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
 ++all;auto &y=R[c*n+d];if(nz(x[0],y[0],ps[0]))continue;prime2++;rerank++;
 int r=rk({raw[a],raw[b],raw[c],raw[d]},257);int s=max(rk({obs[a],obs[b],obs[c],obs[d]},ps[0]),rk({obs[a],obs[b],obs[c],obs[d]},ps[1]));bins[r]++;
 if(s<r){cout<<"FAIL "<<a<<" "<<b<<" "<<c<<" "<<d<<" ranks "<<r<<" "<<s<<endl;return 3;}
 }}
 cout<<"OK n="<<n<<" four_subsets="<<all<<" second_prime="<<prime2<<" rank_fallback="<<rerank<<" fallback_rank_bins";for(auto h:bins)cout<<" "<<h;cout<<endl;}
