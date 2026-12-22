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
using H=array<long long,4>;using I=__int128;
static I lo[4],hi[4];static long long totalcmp=0;
I parse(const string&s){I n=0;for(char c:s)n=n*10+c-'0';return n;}
bool lt(const H& a,const H& b){
 if(a==b)return false;
 I L=0,U=0;
 for(int k=0;k<4;k++){long long x=a[k]-b[k];if(x>0){L+=x*lo[k];U+=x*hi[k];}
  else if(x<0){L+=x*hi[k];U+=x*lo[k];}}
 totalcmp++;
 if(L>0)return false;if(U<0)return true;
 cerr<<"undecided exact sign";exit(7);
}
void vec_add(H& a,const H& b){for(int i=0;i<4;i++)a[i]+=b[i];}
ostream& operator<<(ostream& o,const H& a){for(int i=0;i<4;i++)o<<(i?" ":"")<<a[i];return o;}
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
 ifstream wd("F601_EXACT_WEIGHTS_BRACKET.txt");string st,tt;for(int k=0;k<4;k++){wd>>st>>tt;lo[k]=parse(st);hi[k]=parse(tt);}
 vector<H> v(4096),nxt(4096);
 vector<int> pi(4096,-1);
 auto zero=[](){return H{0,0,0,0};};
 for(int id:states){
    int P[3]={id>>8,id>>4&15,id&15};
    H best{1000000000,0,0,0};
    for(int j=0;j<nt;j++){
       H h=zero();
       for(auto&r:T[j]){
          int flags=0;bool live=true;
          for(int g=0;g<3;g++){
             int S=P[g]&r[g];
             if(!S){live=false;break;}
             flags+=S==(1<<marker[g]);
          }
          if(live)h[flags]++;
       }
       if(lt(h,best)){best=h;pi[id]=j;}
    }
    v[id]=best;
 }
 ofstream f("F601_GRAY_EXACT_ALL_COUNTS.tsv");
 for(int d=1;d<=9;d++){
    cout<<"packet "<<d<<" q counts ";
    for(int q=0;q<8;q++)cout<<"["<<v[starts[q]]<<"] ";
    cout<<endl;
    for(int s:states)f<<d<<" "<<s<<" "<<pi[s]<<" "<<v[s]<<endl;
    for(int s:states){auto &M=menus[s];H best{1000000000,0,0,0};int argj=-1;
      for(int j=0;j<int(M.size());j++){
        H h=zero();for(int t:M[j].first)vec_add(h,v[t]);
        if(lt(h,best)){best=h;argj=j;}
      }
      nxt[s]=best;pi[s]=M[argj].second;
    }
    v.swap(nxt);
 }
 cout<<"exact comparisons "<<totalcmp<<endl;
}
