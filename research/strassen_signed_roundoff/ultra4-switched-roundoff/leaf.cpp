#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
using Row=vector<pair<int,int>>;
vector<vector<int>>signrows(vector<Row>&X,int n){
 uint64_t N=0;for(auto&r:X)for(auto [i,p]:r)N|=(1ull<<i);
 vector<int>ids(n,-1);int d=0;for(int i=0;i<n;++i)if(N>>i&1)ids[i]=d++;
 vector<vector<int>> out(1u<<(d-1),vector<int>(X.size()));
 for(unsigned s=0;s<out.size();++s)for(unsigned j=0;j<X.size();++j){int a=0;for(auto [i,p]:X[j])a+=(s>>ids[i]&1)?-p:p;out[s][j]=abs(a);}
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
 return out;
}
int main(){int n,r;while(cin>>n>>r){vector<Row>U(r),V(r);
 for(auto X:{&U,&V})for(auto&v:*X){int t;cin>>t;for(int j=0;j<t;++j){int i,c;cin>>i>>c;v.push_back({i,c});}}
 auto A=signrows(U,n), B=signrows(V,n);int peak=0;
 for(auto&a:A)for(auto&b:B){int v=0;for(int j=0;j<r;++j)v+=a[j]*b[j];peak=max(peak,v);}
 cout<<peak<<" "<<A.size()<<" "<<B.size()<<"\n";
 }}
