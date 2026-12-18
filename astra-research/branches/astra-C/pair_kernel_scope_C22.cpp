#define main verify_program
#include "../../../verify.cpp"
#undef main
#include <chrono>
#include <algorithm>
#include <numeric>
using namespace std;
using P=pair<int,int>;
#ifndef PRIME
#define PRIME 1000000007
#endif
constexpr int MOD=PRIME;
inline int times_mod(int a,int b){
 return int((1LL*a*b)%MOD);
}
int invert(int a){
 int x=1,b=MOD-2;
 while(b){ if(b&1)x=times_mod(x,a);a=times_mod(a,a);b>>=1; }
 return x;
}
int residue(I b){b%=MOD;return int(b<0?b+MOD:b);}
struct Rat {
 int i,v;
};
struct Kernel {
 vector<vector<P>> eq;
 vector<int> order, pivot;
 int peak=0;
 vector<int> bucket,mark,visited;
 int iter=0;
 Kernel(int r):eq(r),pivot(r,-1),bucket(r),mark(r){}
 void insert(vector<P>& t) {
  ++iter;visited.clear();
  auto add=[&](int k, int v){
   if(mark[k]!=iter){bucket[k]=v; mark[k]=iter;visited.push_back(k);}
   else{int sum=int((long long)bucket[k]+v-MOD);bucket[k]=sum<0?sum+MOD:sum;}
  };
  auto reduce=[&](int k,int v){
   int scale=MOD-v;
   if(pivot[k]==-1){add(k,v);return;}
   for(auto [h,c]:eq[k])add(h,times_mod(c,scale));
  };
  for(auto [k,v]:t)reduce(k,v);
  int passes=0;
  while(!visited.empty()){
   int next=int(visited.size());
   bool done=true;
   for(int h=0;h<next;h++){
    int k=visited[h];
    if(bucket[k]&&pivot[k]>=0){
     int v=bucket[k];bucket[k]=0;
     reduce(k,v);done=false;
    }
   }
   if(done)break;
   ++passes;
   if(passes==10){
    sort(visited.begin(),visited.end(),[&](int j,int l){return pivot[j]<pivot[l];});
   }
  }
  int j=-1;
  for(int h:visited)if(bucket[h]&&(j<0||h<j))j=h;
  if(j<0)return;
  int w=invert(bucket[j]);
  for(int h:visited)if(h!=j&&bucket[h])eq[j].emplace_back(h,times_mod(bucket[h],w));
  peak=max(peak,int(eq[j].size()));
  pivot[j]=int(order.size());order.push_back(j);
 }
 vector<vector<P>> solve(){
  vector<vector<P>> ans;
  for(size_t j=0;j<pivot.size();++j)if(pivot[j]<0){
   vector<int> y(pivot.size());
   y[j]=1;
   for(auto it=order.rbegin();it!=order.rend();++it){
    int k=*it;long long t=0;
    for(auto [r,c]:eq[k])if(y[r])t+=times_mod(y[r],c);
    y[k]=residue(-t);
   }
   ans.emplace_back();
   for(int h=0;h<(int)y.size();h++)if(y[h])ans.back().emplace_back(h,y[h]);
  }
  return ans;
 }
};
void scan(const Scheme&s,int side){
 int a=(side+1)%3,b=(side+2)%3,N[3]={s.a,s.b,s.c};
 int u=N[a]*N[b],r=s.rank;
 vector<int> cnt(u),xo(u),kill(r);
 auto loop=[&](int i,auto fun){
  for(auto [p,l]:s.terms[i].f[a])for(auto [q,h]:s.terms[i].f[b])if(residue(l)&&residue(h))fun(p*N[b]+q,l,h);
 };
 for(int i=0;i<r;++i)loop(i,[&](int k,I x,I y){++cnt[k];xo[k]^=i;});
 vector<int> dead;
 auto found=[&](int j){if(!kill[j])kill[j]=1,dead.push_back(j);};
 for(int k=0;k<u;k++)if(cnt[k]==1)found(xo[k]);
 for(size_t j=0;j<dead.size();j++){
  int i=dead[j];
  loop(i,[&](int k,I x,I y){xo[k]^=i;if(--cnt[k]==1)found(xo[k]);});
 }
 int left=r-(int)dead.size();
 cerr<<"side "<<side<<" peeled "<<r-left<<" left "<<left;
 Kernel K(r);
 for(int j:dead){K.eq[j].clear(); K.pivot[j]=K.order.size();K.order.push_back(j);}
 if(left){
  vector<int> rid(u,-1);
  int nz=0;for(int k=0;k<u;k++)if(cnt[k])rid[k]=nz++;
  vector<vector<P>> cols(nz);
  for(int j=0;j<r;j++)if(!kill[j])loop(j,[&](int k,I x,I y){int h=times_mod(residue(x),residue(y));if(h)cols[rid[k]].emplace_back(j,h);});
  vector<int> ids(nz);iota(ids.begin(),ids.end(),0);
  sort(ids.begin(),ids.end(),[&](int l,int r){return cols[l].size()<cols[r].size();});
  for(int k:ids){K.insert(cols[k]);if((int)K.order.size()==r)break;}
 }
 auto ans=K.solve();
 cerr<<" nullity "<<ans.size()<<" peak "<<K.peak<<"\n";
 cout<<"{\"free\":[";int nf=0;
 for(int i=0;i<r;++i)if(K.pivot[i]<0)cout<<(nf++?",":"")<<i;
 cout<<"],\"basis\":[";
 int t=0;
 for(auto&v:ans){
  if(t++)cout<<",";
  cout<<"[";
  for(int j=0;j<(int)v.size();j++)cout<<(j?",":"")<<"["<<v[j].first<<","<<v[j].second<<"]";
  cout<<"]";
 }
 cout<<"]}";
}
int main(int argc,char**argv){
 for(int i=1;i<argc;++i){
  Scheme s(argv[i]);cerr<<argv[i]<<"\n";
  cout<<"[";
  for(int q=0;q<3;q++){if(q)cout<<",";scan(s,q);}
  cout<<"]"<<endl;
 }
 return 0;
}
