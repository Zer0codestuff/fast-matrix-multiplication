#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <cstdio>
using U=uint64_t;
struct Span{
 std::array<int,8> v{};
 bool insert(int x){for(int i=7;i>=0;i--)if(x>>i&1){
  if(v[i])x^=v[i];else{v[i]=x;return true;}
 }return false;}
};
U op(int a,int b){U x=0;for(int i=0;i<8;i++)if(a>>i&1)x|=U(b)<<(8*i);return x;}
int action(int a,U M){int b=0;for(int i=0;i<8;i++)if(a>>i&1)b^=int(M>>(8*i))&255;return b;}
bool idem(U M){for(int i=0;i<8;i++){int a=(M>>(8*i))&255;if(action(a,M)!=a)return false;}return true;}
struct Node{int functional;U P;std::array<uint8_t,256>A;};
std::vector<Node> V;std::vector<std::vector<int>>G;
long long visits=0;
int maxdepth=0,goal=0;
void dfs(const std::vector<int>& U0,Span F,int d){
 ++visits;maxdepth=std::max(maxdepth,d);
 if(d==goal){std::cout<<"UNEXPECTED compatible clique\n";std::exit(5);}
 if((int)U0.size()+d<goal)return;
 auto B=F;int n=d;for(int j:U0)if(B.insert(V[j].functional))++n;
 if(n<goal)return;
 for(unsigned i=0;i<U0.size();i++){
  if((int)(U0.size()-i)+d<goal)break;
  int j=U0[i];auto Q=F;if(!Q.insert(V[j].functional))continue;
  std::vector<int>T;
  std::set_intersection(U0.begin()+i+1,U0.end(),G[j].begin(),G[j].end(),std::back_inserter(T));
  if((int)T.size()+d+1>=goal)dfs(T,Q,d+1);
 }
}
int main(){
 std::vector<U> R;for(int a=1;a<256;a++)for(int b=1;b<256;b++)R.push_back(op(a,b));
 int light,j,d;U M;int old=0;long sum=0;
 auto verify=[&](){
  if(!old)return;
  goal=old==4?4:5;
  int n=V.size();G.assign(n,{});long edges=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   if(V[i].functional==V[j].functional)continue;
   bool ok=true;
   for(int k=0;k<8;k++){
    int a=(V[i].P>>(8*k))&255,b=(V[j].P>>(8*k))&255;
    if(V[j].A[a]!=V[i].A[b]){ok=false;break;}
   }
   if(ok){G[i].push_back(j);G[j].push_back(i);edges++;}
  }
  std::vector<int>P;
  for(int j=0;j<n;j++)if(G[j].size()>=(unsigned)(goal-1))P.push_back(j);
  Span K;K.insert(old);visits=0;maxdepth=0;dfs(P,K,0);
  std::cout<<"light "<<old<<" distinct_directions "<<sum<<" nodes "<<n<<" edges "<<edges<<" certified branches "<<visits<<" maxdepth "<<maxdepth<<"\n";std::cout.flush();
  V.clear();sum=0;
 };
 while(std::cin>>light>>j>>d>>M){
  if(light!=old){verify();old=light;}
  long n0=V.size();
  for(U r:R){
   U P=M^r;if(!idem(P))continue;
   Node x;x.functional=j;x.P=P;
   for(int k=0;k<256;k++)x.A[k]=action(k,P);
   V.push_back(x);
  }
  if((long)V.size()!=n0)sum++;
  // Recomputes distance <=1 from scratch, uses d only to check compatibility.
  if((long)V.size()!=n0&&d>1)return 4;
 }
 verify();
}
