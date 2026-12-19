#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using Row=array<int64_t,63>;using Term=array<Row,3>;
int main(){
 int R;int n[]={7,7,9};cin>>R;vector<Term>a(R);for(int k=0;k<3;++k)for(auto&r:a)for(int z=0;z<n[k]*n[(k+1)%3];++z)cin>>r[k][z];
 auto val=[&](auto &v){int64_t s=0;for(auto&r:v){int64_t w=1;for(int k=0;k<3;++k){int64_t l=0;for(int z=0;z<n[k]*n[(k+1)%3];++z)l+=llabs(r[k][z]);w*=l;}s+=w;}return s;};
 auto apply=[&](auto &v,int k,int i,int j,int t){int p=(k+2)%3,x=(k+1)%3;
 for(auto&r:v){for(int z=0;z<n[x];++z)r[k][i*n[x]+z]+=t*r[k][j*n[x]+z];for(int z=0;z<n[p];++z)r[p][z*n[k]+j]-=t*r[p][z*n[k]+i];}};
 int64_t cur=val(a);
 for(int it=0;it<200;++it){int64_t best=cur;array<int,4>mv{};
 for(int k=0;k<3;++k)for(int i=0;i<n[k];++i)for(int j=0;j<n[k];++j)if(i!=j)for(int t:{1,-1,2,-2}){
 auto tmp=a;apply(tmp,k,i,j,t);auto x=val(tmp);if(x<best){best=x;mv={k,i,j,t};}}
 if(best==cur)break;cur=best;auto[k,i,j,t]=mv;apply(a,k,i,j,t);cout<<k<<" "<<i<<" "<<j<<" "<<t<<" "<<best<<"\n";
 }
}
