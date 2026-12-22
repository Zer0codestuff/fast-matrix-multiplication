#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <vector>
using namespace std;
using Row=vector<int>;
using Term=array<int,3>;
static int L[3][16][16];
static bool alive[4096];
static vector<pair<Row,int>> menus[4096];
int main(){
 ifstream in("F592_TEMPLATE_INPUT.txt");
 int nt,no;in>>nt>>no;for(int z=0,x;z<no;z++)in>>x;
 vector<vector<Term>> T(nt);for(auto&t:T){int k;in>>k;t.resize(k);for(auto&r:t)for(int &x:r)in>>x;}
 const int marker[3]={0,2,3};
 for(int g=0;g<3;g++)for(int P=0;P<16;P++)for(int a=0;a<16;a++){
    int U=0;
    for(int sym=0;sym<4;sym++)if(a>>sym&1){
        int W=0;for(int b=0;b<4;b++)if(P>>b&1)W|=1<<(b^sym);
        if(sym==0)W&=~(1<<marker[g]);U|=W;
    }
    L[g][P][a]=U;
 }
 for(int id=0;id<4096;id++){
   int a=id>>8,b=id>>4&15,c=id&15;
   for(int i=0;i<2;i++)for(int k=0;k<2;k++)for(int j=0;j<2;j++)
     if((a>>(2*i+k)&1)&&(b>>(2*k+j)&1)&&(c>>(2*j+i)&1))alive[id]=true;
 }
 queue<int> bf;bf.push(4095);bool seen[4096]={};seen[4095]=true;
 vector<int> states;
 while(!bf.empty()){
   int id=bf.front();bf.pop();states.push_back(id);
   int a=id>>8,b=id>>4&15,c=id&15;
   map<Row,int> uniq;
   for(int ti=0;ti<nt;ti++){
      Row out;
      for(auto&r:T[ti]){
         int x=L[0][a][r[0]],y=L[1][b][r[1]],z=L[2][c][r[2]];
         int ns=(x<<8)|(y<<4)|z;
         if(alive[ns])out.push_back(ns);
      }
      sort(out.begin(),out.end());
      uniq.emplace(out,ti);
   }
   for(auto &[x,j]:uniq){
      bool weak=false;
      for(auto &[y,k]:uniq)if(y.size()<x.size()&&includes(x.begin(),x.end(),y.begin(),y.end())){weak=true;break;}
      if(weak)continue;
      menus[id].push_back({x,j});
      for(int ns:x)if(!seen[ns]){seen[ns]=true;bf.push(ns);}
   }
 }
 int rowcount=0,maxrows=0;
 for(int s:states){rowcount+=menus[s].size();maxrows=max(maxrows,int(menus[s].size()));}
 cerr<<"states "<<states.size()<<" rows "<<rowcount<<" maxrows "<<maxrows<<endl;
 vector<long double> v(4096,0),nxt(4096,0);
 for(int s:states)v[s]=1;
 vector<int> pi(4096,-1);
 cout.precision(17);
 for(int d=1;d<=600;d++){
    #pragma clang loop vectorize(disable)
    for(int s:states){auto &M=menus[s];long double best=1e400L;int arg=-1;
      for(int j=0;j<int(M.size());j++){
        long double p=0;for(int t:M[j].first)p+=v[t];
        if(p<best){best=p;arg=j;}
      }
      nxt[s]=best;pi[s]=arg;
    }
    long double sc=nxt[4095];
    if(d==1||d==10||d%50==0)cout<<"depth "<<d<<" root scale "<<(double)sc<<" exponent "<<(double)log2(sc)<<endl;
    for(int s:states)nxt[s]/=sc;
    v.swap(nxt);
 }
 ofstream f("F597_GRAY_AUTOMATON_OPT_POLICY.tsv");
 for(int s:states){
    auto &r=menus[s][pi[s]];
    f<<s<<" "<<r.second<<" "<<r.first.size();
    for(int v:r.first)f<<" "<<v;
    f<<"\n";
 }
}
