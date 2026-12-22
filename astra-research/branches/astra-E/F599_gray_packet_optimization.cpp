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
 queue<int> bf;bool seen[4096]={};int starts[8];
 for(int q=0;q<8;q++){
    int p[3];for(int i=0;i<3;i++)p[i]=15^((q>>(2-i)&1)?1<<marker[i]:0);
    int id=(p[0]<<8)|(p[1]<<4)|p[2];starts[q]=id;
    if(!seen[id]){bf.push(id);seen[id]=true;}
 }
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
 const long double lambda=6.379030726988086L, z=lambda*lambda,A=18/(z-19);
 long double W[8]={1,A,A,(12+14*A)/z,A,(12+14*A)/z,(12+14*A)/z,(8+6*A)/z};
 vector<long double> v(4096,0),nxt(4096,0);
 vector<int> pi(4096,-1);
 for(int id:states){
    int P[3]={id>>8,id>>4&15,id&15};
    long double best=1e300L;
    for(int j=0;j<nt;j++){
       long double sum=0;
       for(auto&r:T[j]){
          int flags=0;bool live=true;
          for(int g=0;g<3;g++){
             int S=P[g]&r[g];
             if(!S){live=false;break;}
             flags|=(S==(1<<marker[g]))<<(2-g);
          }
          if(live)sum+=W[flags];
          if(sum>best+1e-12L)break;
       }
       if(sum<best-1e-12L){best=sum;pi[id]=j;}
    }
    v[id]=best/lambda;
 }
 cout.precision(17);
 ofstream f("F599_GRAY_PACKET_POLICIES.tsv");
 for(int d=1;d<=60;d++){
    cout<<"packet "<<d<<" q ratios ";
    for(int q=0;q<8;q++)cout<<(double)(v[starts[q]]/W[q])<<" ";
    if(d==1){cout<<endl;for(int s:states)f<<1<<" "<<s<<" "<<pi[s]<<"\n";}
    long double minr=1e300L;int arg=0;
    for(int s:states){auto &M=menus[s];long double best=1e300L;int argj=-1;
      for(int j=0;j<int(M.size());j++){
        long double p=0;for(int t:M[j].first)p+=v[t];
        if(p<best-1e-14L){best=p;argj=j;}
      }
      nxt[s]=best/lambda;pi[s]=M[argj].second;
      if(nxt[s]/v[s]<minr){minr=nxt[s]/v[s];arg=s;}
    }
    cout<<" min_growth "<<(double)minr<<" phase "<<arg<<endl;
    for(int s:states)f<<d+1<<" "<<s<<" "<<pi[s]<<"\n";
    v.swap(nxt);
 }
}
