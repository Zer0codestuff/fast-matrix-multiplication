#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <map>
#include <cassert>
using namespace std;
using Z=int64_t;using U=uint64_t;using I=__int128_t;using J=__uint128_t;
constexpr U P=(1ULL<<61)-1;
U md(I x){x%=P;return x<0?x+P:x;}
U mul(U x,U y){J z=J(x)*y;U a=(z&P)+(z>>61);return a>=P?a-P:a;}
U add(U x,U y){U a=x+y;return a>=P?a-P:a;}
U inv(U x){U a=1;for(U e=P-2;e;e>>=1,x=mul(x,x))if(e&1)a=mul(a,x);return a;}
using V=array<Z,3>;
Z dt(V a,V b,V c){I d=I(a[0])*(I(b[1])*c[2]-I(b[2])*c[1])-I(a[1])*(I(b[0])*c[2]-I(b[2])*c[0])+I(a[2])*(I(b[0])*c[1]-I(b[1])*c[0]);assert(d>=INT64_MIN&&d<=INT64_MAX);return Z(d);}
struct Row{U key;array<uint16_t,3>s;};
int main(int argc,char**argv){
 if(argc!=3)return 2;ifstream pin(argv[1]);int n;pin>>n;vector<V>C(n);vector<U>h(n);vector<int>w(n);vector<array<int,66>>Q(n);
 for(int i=0;i<n;i++){for(Z&c:C[i])pin>>c;pin>>h[i]>>w[i];for(int&r:Q[i])pin>>r;}
 assert(n==286);int axis=stoi(argv[2]);V target{};target[axis]=1;vector<Row>rows;rows.reserve(n*(n-1)*(n-2)/6);long long checks=0,dependent=0,aux=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){bool two=false;for(int u=0;u<3;u++)for(int v=u+1;v<3;v++)two|=md(I(C[i][u])*C[j][v]-I(C[i][v])*C[j][u])!=0;if(!two)return 6;}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
   Z d=dt(C[i],C[j],C[k]);checks++;
   if(!d){
      dependent++;int a=-1,b=-1;Z dr=0;
      for(int p=0;p<3;p++)for(int q=p+1;q<3;q++){Z x=C[i][p]*C[j][q]-C[i][q]*C[j][p];if(x){a=p;b=q;dr=x;}}
      if(a<0)return 5;
      for(int t=0;t<66;t++){I x=I(C[k][a])*C[j][b]-I(C[k][b])*C[j][a];I y=I(C[i][a])*C[k][b]-I(C[i][b])*C[k][a];if(I(dr)*Q[k][t]!=x*Q[i][t]+y*Q[j][t]){cout<<"FAIL "<<i<<" "<<j<<" "<<k<<endl;return 3;}}
      continue;}
   assert(md(d)!=0);
   Z x=dt(target,C[j],C[k]),y=dt(C[i],target,C[k]),z=dt(C[i],C[j],target);
   if(x==0||y==0||z==0){aux++;continue;}
   assert(md(d)!=0);U hsh=mul(add(add(mul(md(x),h[i]),mul(md(y),h[j])),mul(md(z),h[k])),inv(md(d)));
   array<uint16_t,3>v{uint16_t(i),uint16_t(j),uint16_t(k)};rows.push_back({hsh,v});
 }
 sort(rows.begin(),rows.end(),[](auto&a,auto&b){return a.key<b.key;});
 array<int64_t,10>hist{};int largest=0,high=0;uint64_t edge_count=0,skip_zero=0;
 for(int start=0,end;start<int(rows.size());start=end){
    end=start+1;while(end<int(rows.size())&&rows[end].key==rows[start].key)end++;
    if(rows[start].key==0){skip_zero+=end-start;continue;}
    largest=max(largest,end-start);edge_count+=end-start;
    int opt=0;
    auto rec=[&](auto &self,int rem,int c0,int c1,int c2,int c3,int c4,int c5)->bool{
     int j=start;while(j<end){bool hit=false;for(int z:rows[j].s)if(z==c0||z==c1||z==c2||z==c3||z==c4||z==c5){hit=true;break;}if(!hit)break;j++;}
     if(j==end)return true;
     if(!rem)return false;
     for(int z:rows[j].s)if(z<283&&w[z]<=rem&&self(self,rem-w[z],z,c0,c1,c2,c3,c4))return true;
     return false;
    };
    for(opt=1;opt<=6;opt++)if(rec(rec,opt,-1,-1,-1,-1,-1,-1))break;
    hist[opt]++;
    if(opt>3&&high++<5){cerr<<"high "<<axis<<" "<<rows[start].key<<" edges";for(int j=start;j<end;j++){cerr<<" [";for(int z:rows[j].s)cerr<<z<<",";cerr<<"]";}cerr<<endl;}
 }
 cout<<"axis "<<axis<<" triples "<<checks<<" genuine_dependent "<<dependent<<" zero-coefficient "<<aux<<" nonzero projected hash "<<edge_count<<" zero-hash "<<skip_zero<<" largest bucket "<<largest<<" weighted histogram";
 for(int i=0;i<=7;i++)cout<<" "<<hist[i];cout<<endl;
 return 0;
}
