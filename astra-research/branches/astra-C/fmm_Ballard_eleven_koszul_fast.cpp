#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
#include <string>
using namespace std;
constexpr int N=23,D=9,mod=65521;
int seedv[N][D],invv[mod],rotv[N],fv[3][N][D];
inline int norm(long long x){int z=x%mod;return z<0?z+mod:z;}
vector<int> profile(const vector<int>& ids, int m){
 int E[D][D]{};
 vector<int> out;
 for(int k:ids){
  int V[D];for(int i=0;i<D;i++)V[i]=norm(fv[m][k][i]);
  for(int j=0;j<D;j++){
   if(!V[j])continue;
   if(!E[j][j]){
    int h=invv[V[j]];for(int z=j;z<D;z++)E[j][z]=(long long)h*V[z]%mod;
    out.push_back(j);break;
   }
   for(int z=j+1;z<D;z++)V[z]=norm(V[z]-(long long)V[j]*E[j][z]);
   V[j]=0;
  }
 }
 sort(out.begin(),out.end());
 return out;
}
vector<int> subsets(int n,int p){
 vector<int> out;
 for(int i=0;i<(1<<n);i++)if(__builtin_popcount(i)==p)out.push_back(i);
 return out;
}
int binom(int n,int r){int v=1;for(int i=1;i<=r;i++)v=v*(n-i+1)/i;return v;}
int brute_rank(vector<int>& A,int nr,int nc,int stop){
 int r=0;
 for(int j=0;j<nc;j++){
  int i=r;while(i<nr&&!A[i*nc+j])i++;
  if(i==nr)continue;
  if(i!=r)for(int z=j;z<nc;z++)swap(A[i*nc+z],A[r*nc+z]);
  if(++r>=stop||r==nr)break;
  int off=(r-1)*nc,h=invv[A[off+j]];
  for(int z=j+1;z<nc;z++)A[off+z]=(long long)h*A[off+z]%mod;
  for(int k=r;k<nr;k++){
   int u=A[k*nc+j];if(!u)continue;
   int t=k*nc;
   for(int z=j+1;z<nc;z++)A[t+z]=norm(A[t+z]-(long long)u*A[off+z]);
  }
 }
 return r;
}
int test_kosz(const vector<int>& T,int d,int b,int c,int p,int stop){
 auto S=subsets(d,p);auto V=subsets(d,p+1);
 int ix[1<<D];for(int i=0;i<(int)V.size();i++)ix[V[i]]=i;
 int nr=V.size()*c,nc=S.size()*b;
 vector<int> A(nr*nc);
 for(int j=0;j<(int)S.size();j++)for(int l=0;l<d;l++){
  if(S[j]>>l&1)continue;
  auto t=ix[S[j]+(1<<l)];int s=1-2*(__builtin_popcount(S[j]&((1<<l)-1))&1);
  for(int u=0;u<b;u++)for(int v=0;v<c;v++){
   int f=T[(l*b+u)*c+v];A[(t*c+v)*nc+(j*b+u)]=s==1?f:((!f)?0:mod-f);
  }
 }
 return brute_rank(A,nr,nc,stop);
}
int main(int argc,char **argv){
 if(argc<7)return 1;
 int mink=atoi(argv[3]),maxk=atoi(argv[4]),trials=atoi(argv[5]);mt19937 rng(237);
 ifstream s(argv[1]);for(int i=0;i<N;i++){s>>rotv[i];for(int j=0;j<D;j++)s>>seedv[i][j];}
 for(int i=0;i<N;i++)for(int j=0;j<D;j++){
  fv[0][i][j]=seedv[i][j];fv[1][i][j]=seedv[rotv[rotv[i]]][j];fv[2][i][j]=seedv[rotv[i]][j];
 }
 invv[1]=1;for(int i=2;i<mod;i++)invv[i]=mod-((long long)(mod/i)*invv[mod%i]%mod);
 ifstream in(argv[2]);ofstream out(argv[6]);int n,mask,u,v,w;long long nn=0,todo=0;
 int cnt[12][12]{};
 while(in>>n>>mask>>u>>v>>w){
  if(n<mink||n>maxk)continue;
  vector<int> ids;for(int i=0;i<N;i++)if(mask>>i&1)ids.push_back(i);
  vector<int> W[3];for(int m=0;m<3;m++)W[m]=profile(ids,m);
  array<int,3> dims={(int)W[0].size(),(int)W[1].size(),(int)W[2].size()};
  int best=max({dims[0],dims[1],dims[2]});
  for(int m=0;m<3&&best<n;m++){
   auto &X=W[m],&Y=W[(m+1)%3],&Z=W[(m+2)%3];int b=Y.size(),c=Z.size();
   vector<int> T(X.size()*b*c);
   for(int i=0;i<(int)X.size();i++)for(int j=0;j<b;j++)for(int k=0;k<c;k++){
    int t=0;for(int q:ids)t+=fv[m][q][X[i]]*fv[(m+1)%3][q][Y[j]]*fv[(m+2)%3][q][Z[k]];
    T[(i*b+j)*c+k]=norm(t);
   }
   for(int d=X.size();d>=3&&best<n;d--){
    int p=(d-1)/2,capa=binom(d-1,p),stop=capa*(n-1)+1;
    if(min(b*binom(d,p),c*binom(d,p+1))<stop)continue;
    int itr=(d==(int)X.size())?1:trials;
    for(int q=0;q<itr&&best<n;q++){
     vector<int> U(d*b*c);
     if(d==(int)X.size())U=T;
     else for(int i=0;i<d;i++)for(int j=0;j<(int)X.size();j++){
      int f=(int)(rng()%5)-2;
      if(f)for(int k=0;k<b*c;k++)U[i*b*c+k]=norm(U[i*b*c+k]+f*T[j*b*c+k]);
     }
     int r=test_kosz(U,d,b,c,p,stop),lo=(r+capa-1)/capa;best=max(best,lo);
    }
   }
  }
  cnt[n][best]++;nn++;
  if(best<n){todo++;out<<n<<" "<<mask<<" "<<best<<" "<<dims[0]<<" "<<dims[1]<<" "<<dims[2]<<"\n";out.flush();}
  if(nn%2500==0)cerr<<"tested "<<nn<<" remain "<<todo<<"\n";
 }
 for(int i=mink;i<=maxk;i++)for(int j=1;j<=i;j++)if(cnt[i][j])cerr<<"hist "<<i<<" "<<j<<" "<<cnt[i][j]<<"\n";
}
