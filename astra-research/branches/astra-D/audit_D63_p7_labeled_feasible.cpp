#include <cassert>
#include <cstdint>
#include <array>
#include <vector>
#include <unordered_map>
#include <iostream>
using namespace std;
using I=__int128_t; using U=uint64_t;
struct Span{U mask;int rows;array<array<int64_t,7>,4> v{};};
I det(const I A[4][4],const vector<int>&r,const vector<int>&c,int k){
 if(k==1)return A[r[0]][c[0]];
 if(k==2)return A[r[0]][c[0]]*A[r[1]][c[1]]-A[r[0]][c[1]]*A[r[1]][c[0]];
 vector<int>L(r.begin()+1,r.end());I z=0;for(int j=0;j<k;j++){vector<int>K;for(int i=0;i<k;i++)if(i!=j)K.push_back(c[i]);I w=A[r[0]][c[j]]*det(A,L,K,k-1);z+=j%2?-w:w;}return z;
}
bool paired(int r,const Span& l,const Span& s){
 const int d=r+l.rows+s.rows-7;if(d<=0)return true;if(d>min(l.rows,s.rows))return false;
 I A[4][4]{};for(int i=0;i<s.rows;i++)for(int j=0;j<l.rows;j++)for(int k=0;k<7;k++)A[i][j]+=I(s.v[i][k])*l.v[j][k];
 if(d==1){for(int i=0;i<s.rows;i++)for(int j=0;j<l.rows;j++)if(A[i][j])return true;return false;}
 if(d==2){for(int i=0;i<s.rows;i++)for(int j=i+1;j<s.rows;j++)for(int k=0;k<l.rows;k++)for(int h=k+1;h<l.rows;h++)if(A[i][k]*A[j][h]-A[i][h]*A[j][k])return true;return false;}
 for(int x=0;x<(1<<s.rows);x++)if(__builtin_popcount(x)==d)for(int y=0;y<(1<<l.rows);y++)if(__builtin_popcount(y)==d){vector<int>R,C;for(int i=0;i<s.rows;i++)if(x>>i&1)R.push_back(i);for(int i=0;i<l.rows;i++)if(y>>i&1)C.push_back(i);if(det(A,R,C,d))return true;}
 return false;
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int r,L,M;if(!(cin>>r>>L>>M)||r<3||r>7)return 2;vector<Span>A(L),B(M);
 auto read=[](auto& V){for(auto& x:V){cin>>x.mask>>x.rows;assert(x.rows<=4);for(int i=0;i<x.rows;i++)for(auto& q:x.v[i])cin>>q;}};read(A);read(B);
 unordered_map<U,pair<int,int>> good; uint64_t tests=0;
 for(int l=0;l<L;l++)for(int m=0;m<M;m++){auto z=A[l].mask|B[m].mask;if(good.find(z)!=good.end())continue;tests++;if(paired(r,A[l],B[m]))good[z]={l,m};}
 cout<<tests<<'\n';for(auto [z,ij]:good)cout<<z<<' '<<ij.first<<' '<<ij.second<<'\n';
}
