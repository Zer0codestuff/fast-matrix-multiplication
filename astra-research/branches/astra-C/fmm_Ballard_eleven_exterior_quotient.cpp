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

vector<int> prof(int A[N][D], const vector<int>& ids, int d){
 int E[D][D]{};vector<int> out;
 for(int k:ids){
  int V[D];for(int i=0;i<d;i++)V[i]=norm(A[k][i]);
  for(int j=0;j<d;j++)if(V[j]){
   if(!E[j][j]){int z=invv[V[j]];for(int u=j;u<d;u++)E[j][u]=norm((long long)V[u]*z);out.push_back(j);break;}
   int z=V[j];for(int u=j;u<d;u++)V[u]=norm(V[u]-(long long)z*E[j][u]);
  }
 }
 return out;
}
int quotient_test(const vector<int>& in,int kill_mode,int term,int trials,mt19937& rng){
 int V[3][N][D]; int ds[3]={D,D,D};ds[kill_mode]--;
 int pivot=0;while(pivot<D&&!fv[kill_mode][term][pivot])pivot++;
 if(pivot>=D)return 0;
 int iv=invv[norm(fv[kill_mode][term][pivot])];
 for(int m=0;m<3;m++)for(int k:in){
  for(int j=0,i=0;j<D;j++){
   if(m==kill_mode&&j==pivot)continue;
   V[m][k][i++]=m==kill_mode?norm(fv[m][k][j]-(long long)fv[m][term][j]*fv[m][k][pivot]*iv):norm(fv[m][k][j]);
  }
 }
 vector<int> W[3];for(int m=0;m<3;m++)W[m]=prof(V[m],in,ds[m]);int best=0;
 for(int m=0;m<3;m++){
  auto &X=W[m],&Y=W[(m+1)%3],&Z=W[(m+2)%3];int b=Y.size(),c=Z.size();
  vector<int> T(X.size()*b*c);
  for(int i=0;i<(int)X.size();i++)for(int j=0;j<b;j++)for(int k=0;k<c;k++){
   long long t=0;for(int q:in)t+=((long long)V[m][q][X[i]]*V[(m+1)%3][q][Y[j]]%mod)*V[(m+2)%3][q][Z[k]];
   T[(i*b+j)*c+k]=norm(t);
  }
  for(int d=X.size();d>=3;d--){
   int p=(d-1)/2,capa=binom(d-1,p),stop=9*capa+1;
   if(min(b*binom(d,p),c*binom(d,p+1))<stop)continue;
   int rr=-1;
   for(int q=0;q<((d==(int)X.size())?1:trials);q++){
    vector<int> A(d*b*c);
    if(d==(int)X.size())A=T;
    else for(int i=0;i<d;i++)for(int j=0;j<(int)X.size();j++){
     int f=(int)(rng()%5)-2;
     if(f)for(int k=0;k<b*c;k++)A[i*b*c+k]=norm(A[i*b*c+k]+f*T[j*b*c+k]);
    }
    int r=test_kosz(A,d,b,c,p,stop),lo=(r+capa-1)/capa;best=max(best,lo);rr=r;
    if(lo>=10)return lo;
   }
  }
 }
 return best;
}
int main(int argc,char **argv){
 if(argc<6)return 1;
 int trials=atoi(argv[3]),rowmax=atoi(argv[4]);mt19937 rng(690);
 ifstream s(argv[1]);for(int i=0;i<N;i++){s>>rotv[i];for(int j=0;j<D;j++)s>>seedv[i][j];}
 for(int i=0;i<N;i++)for(int j=0;j<D;j++){
  fv[0][i][j]=seedv[i][j];fv[1][i][j]=seedv[rotv[rotv[i]]][j];fv[2][i][j]=seedv[rotv[i]][j];
 }
 invv[1]=1;for(int i=2;i<mod;i++)invv[i]=mod-((long long)(mod/i)*invv[mod%i]%mod);
 ifstream in(argv[2]);ofstream out(argv[5]);int n,mask,u,v,w,z;long long nn=0,proved=0,totaltests=0;int ext0=0;
 while((rowmax<=0||nn<rowmax)&&in>>n>>mask>>u>>v>>w>>z){
  if(n!=11)continue;nn++;
  vector<int> ids;for(int i=0;i<N;i++)if(mask>>i&1)ids.push_back(i);
  bool solved=false,any=false;
  int ranks[]={int(profile(ids,0).size()),int(profile(ids,1).size()),int(profile(ids,2).size())};
  for(int q:ids){
   vector<int> other;for(int r:ids)if(r!=q)other.push_back(r);
   int f=-1;for(int m=0;m<3;m++)if((int)profile(other,m).size()<ranks[m]){f=m;break;}
   if(f<0)continue;any=true;
   for(int m=0;m<3;m++)if(m!=f){
    totaltests++;
    int r=quotient_test(other,m,q,trials,rng);
    if(r>=10){out<<mask<<" "<<q<<" "<<f<<" "<<m<<" "<<r<<"\n";out.flush();solved=true;proved++;break;}
   }
   if(solved)break;
  }
  if(!any)ext0++;
  if(nn%100==0)cerr<<"tested "<<nn<<" proved "<<proved<<" no_ext "<<ext0<<" rank tests "<<totaltests<<"\n";
 }
 cerr<<"total "<<nn<<" proved "<<proved<<" no_ext "<<ext0<<" rank tests "<<totaltests<<"\n";
}
