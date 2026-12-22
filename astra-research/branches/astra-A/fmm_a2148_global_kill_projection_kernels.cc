#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <cassert>
#include <chrono>
#include <random>
#include <unordered_set>
using namespace std;using U=uint64_t;using T=array<U,3>;
struct B{
 array<U,36>v{};int d=0;
 U rem(U x)const{for(int j=35;j>=0;j--)if(x>>j&1 && v[j])x^=v[j];return x;}
 bool add(U x){for(;x;){int j=63-__builtin_clzll(x);if(!v[j]){v[j]=x;d++;return true;}x^=v[j];}return false;}
};
struct State{array<B,3>K,Both;};
struct Job{State init;vector<T>act,out;vector<array<int,3>>redundant;array<int,3>dim;};
vector<Job>J;
mt19937_64 g;
uint64_t nodes=0,dead=0,cut=0,won=0;
uint64_t runnodes=0;uint64_t budget,ntarget;
chrono::steady_clock::time_point t_start;int maxms;
int elapsed(){return chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-t_start).count();}
vector<unordered_set<U>>Seen;
int consume(Job const&q,State& s,int j,vector<int>left,int depth){
 if(++runnodes>budget||(runnodes%128==0 && elapsed()>maxms))return 2;
 nodes++;
 int chosen=-1;T rx{};array<bool,3>ax{};int c0=4;vector<int>save;vector<array<U,3>> rows;
 for(int i:left){
   T r{};array<bool,3>a{};bool stop=false;int count=0;
   for(int h=0;h<3;h++){
     r[h]=s.K[h].rem(q.out[i][h]);if(!r[h]){stop=true;break;}
     a[h]=s.Both[h].rem(r[h])!=0;count+=a[h];
   }
   if(stop)continue;
   if(!count){dead++;return 0;}
   save.push_back(i);rows.push_back(r);
   if(count<c0 || (count==c0&&g()%8==0)){c0=count;chosen=i;rx=r;ax=a;}
 }
 if(chosen<0){
   U key=0;for(int h=0;h<3;h++)for(U x:s.K[h].v){key^=x+0x9e3779b97f4a7c15ULL+(key<<6)+(key>>2);key=(key<<5)|(key>>59);}
   if(Seen[j].insert(key).second){won++;cout<<"witness "<<j<<" "<<nodes<<" "<<depth<<"\n";for(int h=0;h<3;h++){cout<<s.K[h].d;for(U x:s.K[h].v)if(x)cout<<" "<<x;cout<<"\n";}cout<<flush;}
   return 1;
 }
 array<pair<int,int>,3>scores{};
 for(int h=0;h<3;h++){
   int m=-10000;
   if(ax[h]){m=0;for(auto&r:rows)m+=int(r[h]==rx[h])*12;m-=s.K[h].d;m+=g()%8;}
   scores[h]={-m,h};
 }
 sort(scores.begin(),scores.end());
 for(auto [score,h]:scores){if(!ax[h])continue;
   State t=s;assert(t.K[h].add(rx[h]));assert(t.Both[h].add(rx[h]));
   int ret=consume(q,t,j,save,depth+1);
   if(ret)return ret;
 }
 return 0;
}
int main(int argc,char**argv){if(argc!=5)return 2;ifstream in(argv[1]);int n;in>>n;J.resize(n);Seen.resize(n);
 for(auto&q:J){int a,b;in>>a>>b>>q.dim[0]>>q.dim[1]>>q.dim[2];q.act.resize(a);q.out.resize(b);for(T &t:q.act){in>>t[0]>>t[1]>>t[2];for(int h=0;h<3;h++)q.init.Both[h].add(t[h]);}for(T&t:q.out)in>>t[0]>>t[1]>>t[2];for(int h=0;h<3;h++)assert(q.dim[h]==q.init.Both[h].d);}
 maxms=atoi(argv[2]);ntarget=stoull(argv[3]);g.seed(stoull(argv[4]));t_start=chrono::steady_clock::now();
 vector<int>w=n?vector<int>(n):vector<int>();vector<int> runs(n);vector<U>tally(n);
 while(elapsed()<maxms && won<ntarget){int j=g()%n;State s=J[j].init;vector<int>L(J[j].out.size());for(int i=0;i<(int)L.size();i++)L[i]=i;shuffle(L.begin(),L.end(),g);runnodes=0;budget=10000+(g()%50000);int p=consume(J[j],s,j,L,0);if(p==1)w[j]++;if(!p)cut++;runs[j]++;tally[j]+=runnodes;}
 for(int i=0;i<n;i++)cout<<"done "<<i<<" "<<runs[i]<<" "<<tally[i]<<" "<<w[i]<<" "<<Seen[i].size()<<"\n";
 cout<<"totals "<<nodes<<" "<<dead<<" "<<cut<<" "<<won<<"\n";
}
