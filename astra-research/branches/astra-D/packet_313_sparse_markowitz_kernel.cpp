#include <cstdio>
#include <vector>
#include <array>
#include <utility>
#include <queue>
#include <set>
#include <unordered_set>
#include <algorithm>
#include <fstream>
#include <chrono>
#include <cstdint>
#include <cstdlib>
using P=std::pair<int,int>;
int p;
int mul(int a,int b){return int(uint64_t(a)*b%p);}
int neg(int a){return a?p-a:0;}
int add(int a,int b){a+=b;return a>=p?a-p:a;}
int main(int argc,char**argv){
  if(argc!=5)return 1;
  std::ifstream in(argv[1]);int peel,N,C;in>>p>>peel>>N>>C;if(C!=1)return 2;
  int k,n,r,two;in>>k>>n>>r>>two;
  std::vector<P> parent(N-peel);
  for(auto& q:parent)in>>q.first>>q.second;
  std::vector<std::array<int,3>> layout(N-peel);
  for(auto& q:layout)in>>q[0]>>q[1]>>q[2];
  std::vector<std::vector<P>> rows(r);std::vector<std::unordered_set<int>> cols(n);
  std::priority_queue<P,std::vector<P>,std::greater<P>> Q;
  long edges=0;
  for(int j=0;j<r;j++){
    int t;in>>t;auto& R=rows[j];R.resize(t);edges+=t;
    for(auto& q:R){in>>q.first>>q.second;cols[q.first].insert(j);}
    std::sort(R.begin(),R.end());if(t)Q.emplace(t,j);
  }
  std::vector<int> inv(p);inv[1]=1;for(int a=2;a<p;a++)inv[a]=p-mul(p/a,inv[p%a]);
  long cap=std::atol(argv[3]);
  auto t0=std::chrono::steady_clock::now();
  std::vector<P> opts;std::vector<int> dest;
  int rank=0;std::vector<std::pair<int,std::vector<P>>> steps;
  steps.reserve(n);
  std::vector<uint8_t> used(n,0);
  while(!Q.empty()&&edges<cap){
    opts.clear();long best=0;int R=-1,D=-1,co=0;
    while(!Q.empty()&&opts.size()<24){
      auto q=Q.top();Q.pop();
      if((int)rows[q.second].size()!=q.first||q.first==0)continue;
      if(best&&q.first>opts[0].first+5){Q.push(q);break;}
      opts.push_back(q);
      for(auto [j,w]:rows[q.second]){
        long score=long(q.first-1)*long(cols[j].size()-1);
        if(R<0||score<best){best=score;R=q.second;D=j;co=w;}
      }
      if(best==0&&R>=0)break;
    }
    if(R<0)break;
    for(auto q:opts)if(q.second!=R)Q.push(q);
    auto pivot=std::move(rows[R]);rows[R].clear();edges-=pivot.size();
    for(auto v:pivot)cols[v.first].erase(R);
    dest.assign(cols[D].begin(),cols[D].end());
    int z0=inv[co];
    for(int u:dest){
      auto& J=rows[u];
      auto h=std::lower_bound(J.begin(),J.end(),P(D,0));
      if(h==J.end()||h->first!=D)return 3;
      int s=neg(mul(h->second,z0));
      std::vector<P> W;W.reserve(J.size()+pivot.size());
      size_t a=0,b=0;
      while(a<J.size()||b<pivot.size()){
        if(b==pivot.size()||(a<J.size()&&J[a].first<pivot[b].first)){W.push_back(J[a++]);continue;}
        if(a==J.size()||pivot[b].first<J[a].first){
          int j=pivot[b].first;W.emplace_back(j,mul(s,pivot[b++].second));cols[j].insert(u);continue;
        }
        int j=J[a].first,coef=add(J[a].second,mul(s,pivot[b].second));a++;b++;
        if(coef)W.emplace_back(j,coef);else cols[j].erase(u);
      }
      edges+=int(W.size())-int(J.size());
      J=std::move(W);if(!J.empty())Q.emplace(J.size(),u);
    }
    if(!cols[D].empty())return 4;
    used[D]=1;
    for(auto& q:pivot)q.second=mul(neg(q.second),z0);
    steps.emplace_back(D,std::move(pivot));
    ++rank;
    if(!(rank%250)){
      auto t=std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now()-t0).count();
      printf("pivots %d total_rank_lower %d active columns %d edges %ld pivot (%zu,%zu) score %ld secs %lld\n",rank,rank+peel+two,n-rank,edges,steps.back().second.size(),dest.size(),best,(long long)t);fflush(stdout);
      if(t>=95)break;
    }
  }
  std::ofstream out(argv[2]);out<<"prime "<<p<<"\npeeled "<<peel<<"\ntwo "<<two<<"\nmarkowitz "<<rank<<"\nremaining_columns "<<n-rank<<"\nremaining_edges "<<edges<<"\n"; 
  if(edges)return 5;
  std::vector<int> free;for(int i=0;i<n;i++)if(!used[i])free.push_back(i);
  std::ifstream tags(argv[4]);int j;std::vector<uint8_t> dirty(313,0);while(tags>>j)dirty.at(j)=1;
  std::vector<int> original(n,-1);
  for(int i=0;i<(int)parent.size();i++){auto q=parent[i];if(q.first>=0&&q.second==1)original[q.first]=i;}
  std::ofstream fo(std::string(argv[2])+".free");
  fo<<free.size()<<"\n";for(int u:free){auto z=layout[original.at(u)];fo<<u<<" "<<z[0]<<" "<<z[1]<<" "<<z[2]<<"\n";}
  std::ofstream outk(std::string(argv[2])+".kernel",std::ios::binary);
  std::ofstream outs(std::string(argv[2])+".supports");
  const int numfree=free.size(),csize=parent.size();
  outk.write((const char*)&numfree,sizeof(numfree));outk.write((const char*)&csize,sizeof(csize));
  for(auto q:layout)outk.write((const char*)q.data(),3*sizeof(int));
  std::vector<int> v(n,0);std::vector<uint16_t> outrow(csize);
  for(int i0:free){
    std::fill(v.begin(),v.end(),0);v[i0]=1;
    for(auto it=steps.rbegin();it!=steps.rend();++it){
      uint64_t a=0;
      for(auto [j,w]:it->second)if(j!=it->first)a+=uint64_t(w)*v[j];
      v[it->first]=a%p;
    }
    int nnz=0,dnz=0;std::array<uint8_t,313> support{};int ns=0,ds=0;
    for(int j=0;j<csize;j++){
      auto [q,w]=parent[j];int a=q<0?0:mul(w,v[q]);outrow[j]=a;if(a)nnz++,dnz+=dirty[layout[j][0]],support[layout[j][0]]=1;
    }
    for(int j=0;j<313;j++)if(support[j])ns++,ds+=dirty[j];
    outs<<i0<<" "<<ns<<" "<<ds<<" "<<nnz<<" "<<dnz<<"\n";
    outk.write((const char*)outrow.data(),sizeof(uint16_t)*csize);
  }
  printf("all %zu basis vectors replayed\n",free.size());fflush(stdout);
}
