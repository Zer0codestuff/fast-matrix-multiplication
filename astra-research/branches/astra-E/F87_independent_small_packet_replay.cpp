// Independent exact certificates for the rank-nine packets; input by F87_export_packet_replay_input.py.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
using namespace std;
using I=int64_t;using Z=__int128_t;
constexpr int P=65521,Q=10000019;
array<int,3>D;int W[40][2],U[40][3][18],wP[40],wQ[40];
template<int p> int mod(I v){v%=p;return int(v<0?v+p:v);}
template<int p> int inverse(int a){I x=1,z=a;assert(a);for(int k=p-2;k;k>>=1,z=z*z%p)if(k&1)x=x*z%p;return int(x);}
using M=array<array<int,8>,8>;
M matmul(const M&A,const M&B){M C{};for(int i=0;i<8;i++)for(int j=0;j<8;j++){I s=0;for(int k=0;k<8;k++)s+=I(A[i][k])*B[k][j];C[i][j]=mod<P>(s);}return C;}
M inv(M s){M z{};for(int j=0;j<8;j++)z[j][j]=1;
 for(int j=0;j<8;j++){int k=j;while(k<8&&!s[k][j])++k;assert(k<8);swap(s[k],s[j]);swap(z[k],z[j]);int g=inverse<P>(s[j][j]);for(int i=0;i<8;i++){s[j][i]=mod<P>(I(g)*s[j][i]);z[j][i]=mod<P>(I(g)*z[j][i]);}
  for(int k=0;k<8;k++)if(k!=j){int g=s[k][j];if(g)for(int i=0;i<8;i++){s[k][i]=mod<P>(s[k][i]-I(g)*s[j][i]);z[k][i]=mod<P>(z[k][i]-I(g)*z[j][i]);}}}
 return z;
}
vector<int> choosecol(const array<int,9>&S,int ax){int A[9][18];for(int i=0;i<9;i++)for(int j=0;j<D[ax];j++)A[i][j]=mod<Q>(U[S[i]][ax][j]);vector<int> V;
 for(int j=0;j<D[ax];j++){int r=V.size(),k=r;while(k<9&&!A[k][j])++k;if(k==9)continue;swap(A[k],A[r]);V.push_back(j);int g=inverse<Q>(A[r][j]);for(int u=j+1;u<D[ax];u++)A[r][u]=mod<Q>(I(A[r][u])*g);
  for(int k=r+1;k<9;k++)if(A[k][j])for(int u=j+1;u<D[ax];u++)A[k][u]=mod<Q>(A[k][u]-I(A[k][j])*A[r][u]);}
 return V;
}
int flrank(vector<int> A,int m,int n,int need){int r=0;vector<int> H(m);for(int i=0;i<m;i++)H[i]=i*n;for(int j=0;j<n&&r<m&&r<need;j++){int k=r;while(k<m&&!A[H[k]+j])++k;if(k==m)continue;swap(H[k],H[r]);int b=H[r],z=inverse<Q>(A[b+j]);for(int q=j+1;q<n;q++)A[b+q]=mod<Q>(I(A[b+q])*z);
  for(int k=r+1;k<m;k++){int b0=H[k],s0=A[b0+j];if(s0)for(int q=j+1;q<n;q++)A[b0+q]=mod<Q>(A[b0+q]-I(s0)*A[b+q]);}
  ++r;}return r;}
int omits(const array<int,9>&S,int ax,const array<int,8>&V){int mask=0;for(int i=0;i<9;i++){Z A[8][8];for(int j=0;j<8;j++)for(int k=0;k<8;k++)A[j][k]=U[S[j+(j>=i)]][ax][V[k]];
  bool good=true;Z prev=1;for(int j=0;j<8;j++){int k=j;while(k<8&&!A[k][j])++k;if(k==8){good=false;break;}swap(A[k],A[j]);Z p=A[j][j];assert(p<1000000000000LL && p> -1000000000000LL);for(int k=j+1;k<8;k++)for(int u=j+1;u<8;u++){Z a=p*A[k][u]-A[k][j]*A[j][u];assert(a%prev==0);A[k][u]=a/prev;}prev=p;}
  if(good)mask|=1<<i;
 }return mask;
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int n,total;for(int&a:D)cin>>a;cin>>n>>total;assert(n==40&&total==816816);for(int k=0;k<n;k++){cin>>W[k][0]>>W[k][1];wP[k]=mod<P>(I(W[k][0])*inverse<P>(W[k][1]));wQ[k]=mod<Q>(I(W[k][0])*inverse<Q>(W[k][1]));for(int a=0;a<3;a++)for(int j=0;j<D[a];j++){cin>>U[k][a][j];assert(abs(U[k][a][j])<=8);}}
 // Certified full dyad independence in all three modes via explicit modular elimination.
 for(int b=0;b<3;b++){int c=(b+1)%3;vector<int>X;for(int k=0;k<n;k++)for(int i=0;i<D[b];i++)for(int j=0;j<D[c];j++)X.push_back(mod<Q>(U[k][b][i]*U[k][c][j]));assert(flrank(X,n,D[b]*D[c],n)==n);}
 array<int,3> cnt{};
 for(int h=0;h<total;h++){int kind;cin>>kind;array<int,9>S;for(int&k:S)cin>>k;assert(kind>=0&&kind<3);++cnt[kind];
  if(kind<2){int a,b,c;array<int,8>B,C;cin>>a>>b>>c;for(int&i:B)cin>>i;for(int&i:C)cin>>i;
   if(kind==1){int m,n0;cin>>m>>n0;assert(m&&n0&&!(m&n0));assert(m==omits(S,b,B)&&n0==omits(S,c,C));continue;}
   vector<int> q(D[a]);for(int&i:q)cin>>i;int i,j,k,l,v;cin>>i>>j>>k>>l>>v;
   auto build=[&](auto z){M L{};for(int r=0;r<8;r++)for(int c0=0;c0<8;c0++){I u=0;for(int b0:S)u+=I(z(b0))*U[b0][b][B[r]]*U[b0][c][C[c0]]*wP[b0];L[r][c0]=mod<P>(u);}return L;};
   M G=inv(build([&](int t){int r=0;for(int a0=0;a0<D[a];a0++)r+=q[a0]*U[t][a][a0];return r;}));
   M X=matmul(build([&](int t){return U[t][a][i];}),G),Y=matmul(build([&](int t){return U[t][a][j];}),G);I z=0;for(int r=0;r<8;r++)z+=I(X[k][r])*Y[r][l]-I(Y[k][r])*X[r][l];assert(v!=0&&mod<P>(z)==v);
  }else{
   array<int,3> orig,Vdim;for(int&k:orig)cin>>k;int j,u,rr,den;cin>>j>>u>>rr>>den;array<int,3> A0{j,(j+1)%3,(j+2)%3};array<vector<int>,3>V;for(int a=0;a<3;a++){V[a]=choosecol(S,A0[a]);Vdim[a]=V[a].size();assert(Vdim[a]<=orig[A0[a]]);}
   auto [a,b,c]=Vdim;vector<int> J,K;int KU[1<<9];for(int x=0;x<(1<<a);x++){int o=__builtin_popcount(unsigned(x));if(o==u)J.push_back(x);if(o==u+1){KU[x]=K.size();K.push_back(x);}}
   int row=int(K.size())*c,col=int(J.size())*b;vector<int>L(row*col);int threshold=8*(u==1?a-1:(a-1)*(a-2)/2)+1;
   for(int i=0;i<a;i++){int T[9][9];for(int j=0;j<b;j++)for(int k=0;k<c;k++){I zz=0;for(int r:S)zz+=I(U[r][A0[0]][V[0][i]])*U[r][A0[1]][V[1][j]]*U[r][A0[2]][V[2][k]]*wQ[r];T[j][k]=mod<Q>(zz);}
     for(size_t h=0;h<J.size();h++){int v=J[h];if(v>>i&1)continue;int ii=KU[v|(1<<i)]*c,jj=h*b;bool neg=__builtin_popcount(unsigned(v&((1<<i)-1)))&1;for(int j=0;j<b;j++)for(int k=0;k<c;k++)L[(ii+k)*col+jj+j]=(neg&&T[j][k])?Q-T[j][k]:T[j][k];}}
   assert(rr>=threshold&&flrank(std::move(L),row,col,threshold)==threshold);
  }
  if((h+1)%200000==0)cerr<<h+1<<" verified\n";
 }
 assert((cnt==array<int,3>{728496,53526,34794}));cout<<"{\"noncommuting\":"<<cnt[0]<<",\"singular\":"<<cnt[1]<<",\"koszul\":"<<cnt[2]<<",\"unresolved\":0,\"pairs\":[40,40,40]}\n";
}
