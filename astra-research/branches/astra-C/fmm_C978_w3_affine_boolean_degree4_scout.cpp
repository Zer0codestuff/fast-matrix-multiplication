#include <algorithm>
#include <array>
#include <string>
#include <vector>
#include <iostream>
using namespace std;
using M=array<uint8_t,9>;
int p,mt[7][7],iv[7],ad[7][7],su[7][7];
M sum(const M&a,const M&b){M r;for(int i=0;i<9;i++)r[i]=ad[a[i]][b[i]];return r;}
M dif(const M&a,const M&b){M r;for(int i=0;i<9;i++)r[i]=su[a[i]][b[i]];return r;}
int lift(M m){
 int g=-1;
 for(int i=0;i<3 && g<0;i++)for(int j=0;j<3;j++)if(i!=j && m[3*i+j]){
  int k=3-i-j;
  g=su[mt[mt[m[3*i+k]][m[3*k+j]]][iv[m[3*i+j]]]][m[3*k+k]];
  break;
 }
 if(g<0){if(m[0]==m[4]||m[0]==m[8])return su[0][m[0]];if(m[4]==m[8])return su[0][m[4]];return -1;}
 for(int z: {0,4,8})m[z]=ad[m[z]][g];
 int i0=0,j0=0;
 bool got=false;
 for(int i=0;i<3&&!got;i++)for(int j=0;j<3;j++)if(m[3*i+j]){i0=i;j0=j;got=true;break;}
 if(!got)return g;
 for(int i=0;i<3;i++)if(i!=i0)for(int j=0;j<3;j++)if(j!=j0&&mt[m[3*i+j]][m[3*i0+j0]]!=mt[m[3*i+j0]][m[3*i0+j]])return -1;
 return g;
}
vector<M> points(){
 vector<array<int,3>> l,r;
 for(int i=0;i<p;i++)for(int j=0;j<p;j++)for(int k=0;k<p;k++){
  if(i||j||k) r.push_back({i,j,k});
  if(i==1||i==0&&j==1||i==0&&j==0&&k==1)l.push_back({i,j,k});
 }
 vector<M> z(1);
 for(auto a:l)for(auto b:r){M x;for(int i=0;i<3;i++)for(int j=0;j<3;j++)x[3*i+j]=mt[a[i]][b[j]];z.push_back(x);}
 return z;
}
void pr(M x){for(auto t:x)cout<<int(t);cout<<" ";}
int main(int argc,char**argv){
 p=atoi(argv[1]);
 for(int a=0;a<p;a++)for(int b=0;b<p;b++){mt[a][b]=a*b%p;ad[a][b]=(a+b)%p;su[a][b]=(a-b+p)%p;if(a*b%p==1)iv[a]=b;}
 auto z=points();
 for(int model: {1,2}) {
   M origin{}; origin[model==1?0:1]=1;
   vector<M> del;for(auto a:z)del.push_back(dif(a,origin));
   const int N=z.size();
   vector<vector<pair<int,int>>> adj(N);
   vector<vector<int8_t>> lifts(N,vector<int8_t>(N,-1));
   unsigned long long m=0,tri=0,quad=0,valid=0;
   for(int a=0;a<N;a++)for(int b=a;b<N;b++){
    int g=lift(sum(z[a],del[b]));
    if(g>=0){adj[a].emplace_back(b,g);lifts[a][b]=g;++m;}
   }
   for(int a=0;a<N;a++)for(auto [b,ab]:adj[a])for(auto [c,bc]:adj[b]){
    int ac=lifts[a][c];if(ac<0)continue;
    int g=lift(sum(sum(z[a],del[b]),del[c]));if(g<0)continue;++tri;
    auto d0=sum(sum(z[a],del[b]),del[c]);
    for(auto [d,cd]:adj[c]){
     int ad=lifts[a][d],bd=lifts[b][d];if(ad<0||bd<0)continue;
     int t1=lift(sum(sum(z[a],del[b]),del[d]));if(t1<0)continue;
     int t2=lift(sum(sum(z[a],del[c]),del[d]));if(t2<0)continue;
     int t3=lift(sum(sum(z[b],del[c]),del[d]));if(t3<0)continue;
     ++quad;
     int h=lift(sum(d0,del[d]));if(h<0)continue;++valid;
     if((h-g-t1-t2-t3+ab+ac+ad+bc+bd+cd+4*p)%p!=0){
      cout<<"nonzero quartic p="<<p<<" model "<<model<<" at ";pr(origin);pr(z[a]);pr(z[b]);pr(z[c]);pr(z[d]);cout<<'\n';return 0;
     }
    }
   }
   cout<<p<<" model "<<model<<" vertices "<<N<<" valid pairs "<<m<<" triples "<<tri<<" quad before final "<<quad<<" valid cubes "<<valid<<" no quartic\n";
 }
}
