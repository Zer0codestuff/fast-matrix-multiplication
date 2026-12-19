#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
// All search quantities integral; the Python replay uses independent, arbitrary-precision arithmetic.
using F=array<int,63>;
using S=array<F,3>;
struct Move{int k,i,j,t,h;}; // h=0 physical shear, h=1 product-pair shear retaining common factor k
bool minsum=false;
int n[3]={7,7,9},size_[3]={49,63,63},r;
struct Tensor{
 vector<S>a;
 array<int,63> e{};
 int adds=0;
 void metrics(){ e.fill(0);adds=0;
 for(auto& row:a){int norms[2]={},nonzero=0;
 for(int k=0;k<3;++k)for(int z=0;z<size_[k];++z){int c=abs(row[k][z]);nonzero+=bool(c);if(k<2)norms[k]+=c;}
 for(int z=0;z<63;++z)e[z]+=abs(row[2][z])*norms[0]*norms[1]; adds+=nonzero;}
 adds-=2*r+63;
 }
 F sorted()const{auto b=e;sort(b.rbegin(),b.rend());if(minsum){int sum=0;for(int e:b)sum+=e;for(int i=62;i>0;--i)b[i]=b[i-1];b[0]=sum;}return b;}
 bool apply(Move m,bool tern){int k=m.k,p=(k+2)%3,x=(k+1)%3,i=m.i,j=m.j,t=m.t;
 if(m.h==0){
 for(int s=0;s<r;++s){auto&row=a[s];
 for(int z=0;z<n[x];++z){auto& c=row[k][i*n[x]+z]; c+=t*row[k][j*n[x]+z];if(tern&&abs(c)>1)return false;}
 for(int z=0;z<n[p];++z){auto& c=row[p][z*n[k]+j];c-=t*row[p][z*n[k]+i];if(tern&&abs(c)>1)return false;}
 }
 }else{
 int sg=0;for(int z=0;z<size_[k];++z)if(a[i][k][z]){sg=a[i][k][z]==a[j][k][z]?1:-1;break;}
 for(int z=0;z<size_[x];++z){auto&c=a[i][x][z];c+=t*a[j][x][z];if(tern&&abs(c)>1)return false;}
 for(int z=0;z<size_[p];++z){auto&c=a[j][p][z];c-=sg*t*a[i][p][z];if(tern&&abs(c)>1)return false;}
 }
 return true;}
 vector<Move> moves()const{vector<Move> v;
 for(int k=0;k<3;++k){for(int i=0;i<n[k];++i)for(int j=0;j<n[k];++j)if(i!=j)for(int t:{1,-1})v.push_back({k,i,j,t,0});
 map<F,vector<int>> gr;for(int s=0;s<r;++s){auto key=a[s][k];auto it=find_if(key.begin(),key.end(),[](int q){return q!=0;});if(it==key.end())throw logic_error("zero term");if(*it<0)for(int& q:key)q=-q;gr[key].push_back(s);}
 for(auto &g:gr)for(int i:g.second)for(int j:g.second)if(i!=j)for(int t:{1,-1})v.push_back({k,i,j,t,1});}
 return v;}
};
int main(int argc,char**argv){
 bool tern=argc<=1||stoi(argv[1]);int budget=argc>2?stoi(argv[2]):200,div=argc>3?stoi(argv[3]):0;mt19937 rng(argc>4?stoi(argv[4]):11);
 minsum=argc>5&&stoi(argv[5]);cin>>r;Tensor base;base.a.resize(r);for(int k=0;k<3;++k)for(int s=0;s<r;++s)for(int z=0;z<size_[k];++z)cin>>base.a[s][k][z];if(!cin)throw logic_error("input");
 base.metrics();for(int it=0;it<budget;++it){
 auto v=base.moves();shuffle(v.begin(),v.end(),rng);
 using Key=pair<F,int>;Key original={base.sorted(),base.adds}; vector<pair<Key,Move>> good;
 for(Move m:v){Tensor trial=base;if(!trial.apply(m,tern))continue;trial.metrics();Key key={trial.sorted(),trial.adds};if(key<original)good.push_back({key,m});}
 if(good.empty())break;stable_sort(good.begin(),good.end(),[](auto&a,auto&b){return a.first<b.first;});int idx=(div&&it%4==0)?rng()%min<int>(div,good.size()):0;
 auto m=good[idx].second;base.apply(m,tern);base.metrics();
 cout<<m.h<<" "<<m.k<<" "<<m.i<<" "<<m.j<<" "<<m.t<<" "<<*max_element(base.e.begin(),base.e.end())<<" "<<base.adds<<"\n";
 }
 return 0;
}
