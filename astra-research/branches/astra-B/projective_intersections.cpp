#include <cassert>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <numeric>
#include <cstdint>
using namespace std;
using R=array<int,16>;
using K=pair<int,int>;
using I=int64_t;
int prime=1009,inv[1009];
int mod(int x){x%=prime;return x<0?x+prime:x;}
I det(I a,I b,I c,I d,I e,I f,I g,I h,I i){return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);}
struct Hash{
 uint64_t operator()(const R& x)const{
   uint64_t h=0x9e3779b97f4a7c15ULL;
   for(int a:x){h^=uint64_t(a+17)+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);}
   return h;
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int N;cin>>N;vector<R> V(N);
 for(auto& row:V)for(int &x:row){cin>>x;assert(abs(x)<=4);}
 inv[1]=1;for(int a=2;a<prime;a++)inv[a]=mod(-int64_t(prime/a)*inv[prime%a]);
 unordered_set<R,Hash> old(V.begin(),V.end());unordered_map<R,vector<K>,Hash> H;
 long long dependent=0,simple=0;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++){
    const int S[4]={a,b,c,d};int P[4][4]={};bool piv[4]={};int sel[4];int rank=0;
    for(int k=0;k<16;k++){
       int row[4]={mod(V[a][k]),mod(V[b][k]),mod(V[c][k]),mod(V[d][k])};
       for(int j=0;j<4;j++)if(row[j]){
          if(piv[j]){
             int zz=row[j];for(int i=j;i<4;i++)row[i]=mod(row[i]-zz*P[j][i]);
          } else {
             int w=inv[row[j]];assert(w);for(int i=j;i<4;i++)P[j][i]=mod(w*row[i]);piv[j]=true;sel[rank++]=k;break;
          }
       }
       if(rank==4)break;
    }
    if(rank!=3)continue;
    I chi[4];
    for(int u=0;u<4;u++){
      int t[3],g=0;for(int z=0;z<4;z++)if(z!=u)t[g++]=S[z];
      I K[3][3];for(int p=0;p<3;p++)for(int q=0;q<3;q++)K[p][q]=V[t[q]][sel[p]];
      chi[u]=(u%2?-1:1)*det(K[0][0],K[0][1],K[0][2],K[1][0],K[1][1],K[1][2],K[2][0],K[2][1],K[2][2]);
    }
    if(any_of(chi,chi+4,[](I v){return v==0;}))continue;
    bool ok=true;for(int i=0;i<16;i++)if(chi[0]*V[a][i]+chi[1]*V[b][i]+chi[2]*V[c][i]+chi[3]*V[d][i]){ok=false;break;}
    if(!ok)continue;dependent++;
    for(int j=1;j<4;j++){
       R z;int div=0;for(int i=0;i<16;i++){z[i]=chi[0]*V[a][i]+chi[j]*V[S[j]][i];div=gcd(div,z[i]);}
       assert(div>0);int s=*find_if(z.begin(),z.end(),[](int c){return c;})<0?-1:1;
       for(int&x:z)x=s*x/div;
       if(old.count(z))continue;
       auto&r=H[z];r.emplace_back(a,S[j]);int k[2],m=0;for(int q=1;q<4;q++)if(q!=j)k[m++]=S[q];r.emplace_back(k[0],k[1]);simple++;
    }
 }
 cout<<H.size()<<' '<<dependent<<' '<<simple<<'\n';
 for(auto&[z,h]:H){
    sort(h.begin(),h.end());h.erase(unique(h.begin(),h.end()),h.end());
    for(int c:z)cout<<c<<' ';cout<<h.size();for(auto [i,j]:h)cout<<' '<<i<<' '<<j;cout<<'\n';
 }
}
