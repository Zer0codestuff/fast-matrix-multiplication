#include <cstdio>
#include <vector>
#include <queue>
#include <array>
#include <algorithm>
#include <map>
#include <fstream>
#include <numeric>
#include <cstdint>
#include <cstdlib>
#include <string>
using P=std::pair<int,int>;
int p;
int prod(int a,int b){return int(uint64_t(a)*b%p);}
int main(int argc,char**argv){
  if(argc<3||argc>6)return 1;
  std::ifstream in(argv[1]);int n;std::array<int,3>d;in>>p>>n>>d[0]>>d[1]>>d[2];
  int U=d[0]*d[1]*d[2];
  std::vector<int> active(n,argc==3);
  if(argc>=4){std::ifstream ids(argv[3]);for(int i;ids>>i;)active.at(i)=1;}
  int omitAxis=argc>=6?std::atoi(argv[5]):-1;
  std::vector<std::vector<P>> rows(U),cols;
  std::vector<std::array<int,3>> layout;
  for(int j=0;j<n;j++){
    std::array<std::vector<P>,3> atom;
    for(int k=0;k<3;k++){
      int l;in>>l;atom[k].resize(l);
      for(auto& q:atom[k])in>>q.first>>q.second;
    }
    if(!active[j])continue;
    for(int k=0;k<3;k++){
      if(omitAxis==k)continue;
      int l=(k+1)%3,m=(k+2)%3;
      for(int q=0;q<d[k];q++){
        if(k==0&&atom[k][0].first==q)continue;
        int col=cols.size();cols.emplace_back();layout.push_back({j,k,q});
        std::array<int,3> z;z[k]=q;
        for(auto L:atom[l])for(auto M:atom[m]){
          z[l]=L.first;z[m]=M.first;
          int row=(z[0]*d[1]+z[1])*d[2]+z[2],coef=prod(L.second,M.second);
          if(!coef)return 2;
          rows[row].emplace_back(col,coef);
          cols[col].emplace_back(row,coef);
        }
      }
    }
  }
  if(argc>=5&&std::string(argv[4])!="-"){
    std::ifstream rhs(argv[4]);int j=cols.size(),a,b,c,coef;cols.emplace_back();layout.push_back({n,3,0});
    while(rhs>>a>>b>>c>>coef){
      int row=(a*d[1]+b)*d[2]+c;
      if(coef){rows[row].emplace_back(j,coef);cols[j].emplace_back(row,coef);}
    }
  }
  std::vector<int> s(U),ok(cols.size(),1);
  std::queue<int> Q;
  long edges=0;
  for(int i=0;i<U;i++){
    s[i]=rows[i].size();edges+=s[i];if(s[i]==1)Q.push(i);
  }
  printf("all rows %d variables %zu edges %ld\n",U,cols.size(),edges);fflush(stdout);
  int peeled=0;
  while(!Q.empty()){
    int i=Q.front();Q.pop();if(s[i]!=1)continue;
    int j=-1;
    for(auto X:rows[i])if(ok[X.first]){j=X.first;break;}
    if(j<0)return 3;
    ok[j]=0;peeled++;
    for(auto Y:cols[j])if(--s[Y.first]==1)Q.push(Y.first);
  }
  if(argc>=5&&std::string(argv[4])!="-")printf("augmentation column %s\n",ok.back()?"retained":"peeled");
  edges=0;int rv=0;for(int a:s)if(a){edges+=a;rv++;}
  printf("peeled %d core variables %zu rows %d edges %ld\n",peeled,cols.size()-peeled,rv,edges);fflush(stdout);
  std::vector<int> parent(cols.size(),-1);
  auto root=[&](int i){while(parent[i]>=0)i=parent[i];return i;};
  for(int i=0;i<U;i++)if(s[i]){
    int j=-1;
    for(auto X:rows[i])if(ok[X.first]){
      int a=root(X.first);
      if(j<0)j=a;
      else if(j!=a){
        if(parent[a]<parent[j])std::swap(a,j);
        parent[j]+=parent[a];parent[a]=j;
      }
    }
  }
  std::map<int,std::vector<int>> components;
  for(int j=0;j<(int)cols.size();j++)if(ok[j])components[root(j)].push_back(j);
  std::vector<std::vector<int>> comp;for(auto& it:components)comp.push_back(it.second);
  std::sort(comp.begin(),comp.end(),[](auto& a,auto& b){return a.size()>b.size();});
  printf("components %zu top sizes",comp.size());for(int i=0;i<std::min((int)comp.size(),30);i++)printf(" %zu",comp[i].size());puts("");
  std::ofstream out(argv[2]);out<<p<<" "<<peeled<<" "<<cols.size()<<" "<<comp.size()<<"\n";
  std::vector<int> visited(U,-1),names(cols.size(),-1);
  for(int k=0;k<(int)comp.size();k++){
    auto& C=comp[k];std::vector<int> R;
    for(int t=0;t<(int)C.size();t++){
      int j=C[t];names[j]=t;
      for(auto v:cols[j])if(visited[v.first]!=k)R.push_back(v.first),visited[v.first]=k;
    }
    out<<k<<" "<<C.size()<<" "<<R.size()<<"\n";
    for(auto j:C){auto v=layout[j];out<<v[0]<<" "<<v[1]<<" "<<v[2]<<"\n";}
    for(int i:R){
      out<<s[i];
      for(auto v:rows[i])if(ok[v.first])out<<" "<<names[v.first]<<" "<<v.second;
      out<<"\n";
    }
  }
}
