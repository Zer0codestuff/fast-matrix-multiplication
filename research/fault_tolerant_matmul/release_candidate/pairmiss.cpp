#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <algorithm>
#include <vector>
using namespace std;
int main(){ifstream f("raw313.txt");int n;f>>n;if(n!=313)return 2;vector<array<int,9>> w(n);for(auto&v:w)for(int k=0;k<9;k++)for(int i=0;i<7;i++){int x;f>>x;if(x%2)v[k]|=1<<i;}
 int N=127*511;vector<array<uint64_t,5>> miss(N);vector<int>wt(N),ord(N);iota(ord.begin(),ord.end(),0);
 for(int b=1;b<512;b++){vector<int>x(n);for(int i=0;i<n;i++)for(int k=0;k<9;k++)if((b>>k)&1)x[i]^=w[i][k];for(int a=1;a<128;a++){int h=(a-1)*511+b-1;for(int i=0;i<n;i++)if(!__builtin_parity(x[i]&a)){miss[h][i/64]|=uint64_t(1)<<(i%64);wt[h]++;}}}
 sort(ord.begin(),ord.end(),[&](int a,int b){return wt[a]<wt[b];});int best=313,ii=-1,jj=-1;unsigned long long pairs=0,skips=0;
 for(int i=0;i<N;i++){int u=ord[i];for(int j=i;j<N;j++){int v=ord[j];if(wt[u]+wt[v]-n>=best){skips+=N-j;break;}pairs++;int h=0;
 for(int k=0;k<5;k++){h+=__builtin_popcountll(miss[u][k]&miss[v][k]);if(h>=best)break;}if(h<best){best=h;ii=u;jj=v;}}}
 cout<<"k1 minimum "<<wt[ord[0]]<<" k2 minimum "<<best<<" witness "<<ii/511+1<<","<<ii%511+1<<" "<<jj/511+1<<","<<jj%511+1<<" exact pairs "<<pairs<<" cardinality-bound skips "<<skips<<endl;}
