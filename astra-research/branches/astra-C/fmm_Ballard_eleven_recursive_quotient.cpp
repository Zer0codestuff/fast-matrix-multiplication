#define main previous_main
#include "fmm_Ballard_eleven_two_rankone_quotient.cpp"
#undef main

#include <tuple>
#include <unordered_set>
constexpr int FULL=(1<<23)-1;
struct State{array<int,3> killed;int used;};
// For a given projection, the removed terms are exactly its killed terms.
uint64_t key(const State& st){
 // At depth <= 5, use ordered slots (5 bits term, 2 bits mode), avoiding overflow.
 uint64_t k=1;
 for(int m=0;m<3;m++)for(int x=st.killed[m];x;x&=x-1)k=(k<<7)|(1+__builtin_ctz(x)+24*m);
 return k;
}
vector<int> bits(int x){vector<int> r;for(;x;x&=x-1)r.push_back(__builtin_ctz(x));return r;}
struct Search{
 int root,maxdepth,trials,limit; mt19937 gen; unordered_set<uint64_t> seen;
 long long tests=0,nodes=0,dupes=0; vector<array<int,3>> witness; int lower=0;
 Search(int m,int d,int t,int l):root(m),maxdepth(d),trials(t),limit(l),gen(697 ^ m){}
 bool dfs(const State& st,int depth){
  if(limit&&nodes>=limit)return false;
  if(!seen.insert(key(st)).second){dupes++;return false;}
  ++nodes;
  vector<int> K[3];for(int m=0;m<3;m++)K[m]=bits(st.killed[m]);
  vector<int> ids=bits(root & ~st.used);
  int VV[3][N][D],ds[3];project(VV,ds,ids,K);
  if(depth==maxdepth){
   tests++;lower=test_all(VV,ds,ids,11-depth,trials,gen);
   return lower>=11-depth;
  }
  vector<array<int,3>> choices;
  int rr[]={int(prof(VV[0],ids,ds[0]).size()),int(prof(VV[1],ids,ds[1]).size()),int(prof(VV[2],ids,ds[2]).size())};
  for(int q:ids){
   // Skip anchors that already vanished in any mode; no rank-one slice there.
   bool vanish=false;
   for(int m=0;m<3;m++) {int nonz=0;for(int z=0;z<ds[m];z++)nonz|=VV[m][q][z];if(!nonz)vanish=true;}
   if(vanish)continue;
   auto other=bits((root & ~st.used)^(1<<q));
   int ext=0;for(int m=0;m<3;m++)if((int)prof(VV[m],other,ds[m]).size()<rr[m])ext|=1<<m;
   for(int m=0;m<3;m++)if(ext&~(1<<m))choices.push_back({q,__builtin_ctz(ext&~(1<<m)),m});
  }
  for(auto a:choices){
   State next=st;next.used|=1<<a[0];next.killed[a[2]]|=1<<a[0];witness.push_back(a);
   if(dfs(next,depth+1))return true;
   witness.pop_back();
  }
  return false;
 }
};
int main(int argc,char **argv){
 if(argc<10)return 1;
 int depth=atoi(argv[3]),trials=atoi(argv[4]),maxrows=atoi(argv[5]),limit=atoi(argv[6]);
 if(depth<1||depth>5)return 2;
 ifstream s(argv[1]);for(int i=0;i<N;i++){s>>rotv[i];for(int j=0;j<D;j++)s>>seedv[i][j];}
 for(int i=0;i<N;i++)for(int j=0;j<D;j++){fv[0][i][j]=seedv[i][j];fv[1][i][j]=seedv[rotv[rotv[i]]][j];fv[2][i][j]=seedv[rotv[i]][j];}
 invv[1]=1;for(int i=2;i<mod;i++)invv[i]=mod-((long long)(mod/i)*invv[mod%i]%mod);
 set<int> skip;
 for(int i=8;i<argc;i++){ifstream f(argv[i]);if(!f)return 3;for(string ln;getline(f,ln);){auto p=ln.find(' ');if(p!=string::npos)skip.insert(stoi(ln.substr(0,p)));}}
 ifstream in(argv[2]);ofstream out(argv[7]);int n,mask,u,v,w,z;long long nn=0,proved=0,totaltests=0,nodes=0,dupes=0;
 while((maxrows<=0||nn<maxrows)&&in>>n>>mask>>u>>v>>w>>z){
  if(n!=11||skip.count(mask))continue;nn++;
  Search ss(mask,depth,trials,limit);
  if(ss.dfs(State{{0,0,0},0},0)){
   out<<mask<<" "<<ss.lower;for(auto a:ss.witness)out<<" "<<a[0]<<" "<<a[1]<<" "<<a[2];out<<"\n";out.flush();proved++;
  }
  totaltests+=ss.tests;nodes+=ss.nodes;dupes+=ss.dupes;
  if(nn%20==0)cerr<<"tested "<<nn<<" proved "<<proved<<" leaf "<<totaltests<<" nodes "<<nodes<<" dupes "<<dupes<<"\n";
 }
 cerr<<"total "<<nn<<" proved "<<proved<<" leaf "<<totaltests<<" nodes "<<nodes<<" dupes "<<dupes<<"\n";
}
