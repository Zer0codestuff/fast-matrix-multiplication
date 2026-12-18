#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <utility>
#include <fstream>
#include <cstdint>
#include <numeric>
using P=std::pair<int,int>;
int p;
int mul(int a,int b){return int(uint64_t(a)*b%p);}
int neg(int a){return a?p-a:0;}
int add(int a,int b){a+=b;return a>=p?a-p:a;}
std::vector<int> inv;
struct DSU{
  std::vector<int> parent,rank,w,dead;
  DSU(int n):parent(n),rank(n,1),w(n,1),dead(n){std::iota(parent.begin(),parent.end(),0);}
  int root(int i){
    int j=parent[i];if(i==j)return i;
    if(parent[j]==j)return j;
    int a=root(j);
    w[i]=mul(w[i],w[j]);return parent[i]=a;
  }
  bool join(int i,int j,int a,int b){
    // roots i,j distinct and alive, a*x_i+b*x_j=0
    if(rank[i]>rank[j]){std::swap(i,j);std::swap(a,b);}
    parent[i]=j;rank[j]+=rank[i];w[i]=mul(neg(b),inv[a]);return true;
  }
};
int main(int argc,char**argv){
  if(argc!=3)return 1;
  std::ifstream in(argv[1]);int peeled,N,C;in>>p>>peeled>>N>>C;
  inv.resize(p);inv[1]=1;for(int a=2;a<p;a++)inv[a]=p-mul(p/a,inv[p%a]);
  std::ofstream out(argv[2]);
  out<<p<<" "<<peeled<<" "<<N<<" "<<C<<"\n";
  for(int z=0;z<C;z++){
    int k,n,r;in>>k>>n>>r;std::vector<std::array<int,3>> layout(n);
    for(auto& q:layout)in>>q[0]>>q[1]>>q[2];
    std::vector<std::vector<P>> rows(r);long Edges=0;
    for(auto& R:rows){int t;in>>t;R.resize(t);Edges+=t;for(auto& x:R)in>>x.first>>x.second;}
    DSU d(n);int total=0;
    for(int it=0;;it++){
      long edges=0;int found=0,nz=0;
      for(auto& R:rows){
        int used=0;
        for(auto [i,b]:R){
          int j=d.root(i);
          if(!d.dead[j])R[used++]={j,mul(b,d.w[i])};
        }
        R.resize(used);if(!used)continue;
        std::sort(R.begin(),R.end());used=0;
        for(int i=0;i<(int)R.size();){
          int j=R[i].first,a=R[i].second;++i;
          while(i<(int)R.size()&&R[i].first==j)a=add(a,R[i++].second);
          if(a)R[used++]={j,a};
        }
        R.resize(used);
        if(used==1){d.dead[R[0].first]=1;R.clear();found++;}
        else if(used==2){d.join(R[0].first,R[1].first,R[0].second,R[1].second);R.clear();found++;}
        else if(used){edges+=used;nz++;}
      }
      total+=found;printf("comp %d pass %d absorbed %d rank %d active columns %d rows %d edges %ld\n",k,it,found,total,n-total,nz,edges);fflush(stdout);
      if(!found)break;
    }
    std::vector<int> names(n,-1);int b=0,m=0;
    for(int i=0;i<n;i++)if(d.parent[i]==i&&!d.dead[i])names[i]=b++;
    for(auto& r:rows)m+=!r.empty();
    out<<k<<" "<<b<<" "<<m<<" "<<total<<"\n";
    for(int i=0;i<n;i++){
      int j=d.root(i);
      if(d.dead[j])out<<"-1 0\n";
      else out<<names[j]<<" "<<d.w[i]<<"\n";
    }
    for(auto& v:layout)out<<v[0]<<" "<<v[1]<<" "<<v[2]<<"\n";
    for(auto& R:rows)if(!R.empty()){
      out<<R.size();
      for(auto v:R)out<<" "<<names[v.first]<<" "<<v.second;
      out<<"\n";
    }
  }
}
