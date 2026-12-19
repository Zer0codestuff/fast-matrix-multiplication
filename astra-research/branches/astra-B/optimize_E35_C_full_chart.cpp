#include <algorithm>
#include <vector>
#include <fstream>
#include <iostream>
#include <random>
#include <cmath>
#include <array>
#include <numeric>
#include <cstdint>
using namespace std; using U=uint64_t;
struct Raw { vector<pair<int,U>> B,C;};
struct Walk{vector<int> s,l;};
struct Search {
 int a,b,c,n; Walk base; vector<Raw> T; vector<U> mb,mc; mt19937 gen;
 Search(char*f,int seed):gen(seed){ifstream F(f);if(!(F>>a>>b>>c>>n))throw runtime_error("invalid dataset header");base.s.resize(a);base.l.resize(c);for(auto&j:base.s)F>>j;for(auto&j:base.l)F>>j;mb.resize(b);mc.resize(c);for(auto&x:mb)F>>x;for(auto&x:mc)F>>x;T.resize(n);for(auto&z:T){for(auto*P:{&z.B,&z.C}){int t;F>>t;P->resize(t); for(auto&x:*P)F>>x.first>>x.second;}}}
 int score(const Walk &v){
  U BM[64],CM[64];auto rev=[](U m,const vector<int>&R){U y=0;while(m){int i=__builtin_ctzll(m);m&=m-1;y|=U(1)<<R[i];}return y;};
  for(int i=0;i<b;i++)BM[i]=rev(mb[i],v.l);
  for(int i=0;i<c;i++)CM[v.l[i]]=rev(mc[i],v.s);
  int t=0;for(auto&R:T){bool z=true;for(auto &entry:R.C)if(entry.second&~CM[entry.first]){z=false;break;}if(!z){z=true;for(auto &entry:R.B)if(entry.second&~BM[entry.first]){z=false;break;}} t+=z;}return t;
 }
 void put(const Walk&v,int val,int baseVal,char *f,int step){ofstream w(f);w<<"{\"score\":"<<val<<",\"rank\":"<<n-val<<",\"seed_rank\":"<<n-baseVal<<",\"step\":"<<step<<",\"order_short\":[";
  for(int i=0;i<a;i++){if(i)w<<',';w<<v.s[i];}w<<"],\"order_long\":[";for(int i=0;i<c;i++){if(i)w<<',';w<<v.l[i];}w<<"]}\n";w.flush();
  cerr<<"checkpoint "<<step<<" rank "<<n-val<<endl;
 }
 void anneal(int budget,char*f){
  int init=score(base),high=init;Walk best=base,v=base;put(best,high,init,f,0);int cur=high;
  for(int k=1;k<=budget;k++){
   if(k%901==0){v=best;cur=high;}
   Walk x=v;
   switch(gen()%8){
    case 0:case 1:case 2:{int p=gen()%a,q=gen()%a;swap(x.s[p],x.s[q]);break;}
    case 3:case 4:case 5:{int p=gen()%c,q=gen()%c;swap(x.l[p],x.l[q]);break;}
    case 6:{int d=a/2,p=gen()%d,q=gen()%d; if(p==q)break;
       for(int &h:x.s){int off=h>=d?d:0;if(h-off==p)h=q+off;else if(h-off==q)h=p+off;}
       for(int &h:x.l){int off=h>=d?d:0;if(h && h-off==p)h=q+off;else if(h && h-off==q)h=p+off;}
       if(!p||!q)x.l=v.l;
       if(!p||!q)x.s=v.s;
       break;}
    default:{int p=gen()%a,q=gen()%a;swap(x.s[p],x.s[q]);p=gen()%c;q=gen()%c;swap(x.l[p],x.l[q]);break;}
   }
   int z=score(x);double t=1+(9+0.12*c)*pow(1-(k%901)/900.,2);
   if(z>=cur || uniform_real_distribution<double>(0,1)(gen)<exp((z-cur)/t)){v=move(x);cur=z;}
   if(cur>high){high=cur;best=v;put(best,high,init,f,k);}
  }
  cout<<"done "<<budget<<' '<<n-high<<' '<<n-init<<endl;
 }
};
int main(int argc,char **argv){if(argc!=5)return 1;Search X(argv[1],stoi(argv[2]));X.anneal(stoi(argv[3]),argv[4]);}
