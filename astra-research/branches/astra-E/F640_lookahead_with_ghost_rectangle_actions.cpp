#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <unordered_map>
#include <vector>
using namespace std;
using Row=vector<int>;
using Term=array<int,3>;
using U=unsigned __int128;
struct H{size_t operator()(U k)const{return uint64_t(k)*0x9e3779b97f4a7c15ULL+uint64_t(k>>64)*0x94d049bb133111ebULL;}};
static int L[3][4][16][16];
static bool alive[4096];
struct A{array<uint16_t,8> row;uint16_t choice;uint8_t size;};
static vector<A> menus[4096];
int main(int argc,char**argv){
 int rounds=argc>1?atoi(argv[1]):200;
 ifstream in("F592_TEMPLATE_INPUT.txt");
 int nt,no;in>>nt>>no;for(int z=0,x;z<no;z++)in>>x;
 vector<vector<Term>> T(nt);for(auto&t:T){int k;in>>k;t.resize(k);for(auto&r:t)for(int &x:r)in>>x;}
 const int marker[3]={0,2,3};
 for(int g=0;g<3;g++)for(int c=0;c<4;c++)for(int P=0;P<16;P++)for(int A0=0;A0<16;A0++){
    int U0=0;
    for(int a=0;a<4;a++)if(A0>>a&1)for(int next=0;next<4;next++){
        int cur=a^(c&next);
        if((P>>cur&1)&&!(cur==marker[g]&&next==marker[g]))U0|=1<<next;
    }
    L[g][c][P][A0]=U0;
 }
 for(int id=0;id<4096;id++){
   int a=id>>8,b=id>>4&15,c=id&15;
   for(int i=0;i<2;i++)for(int k=0;k<2;k++)for(int j=0;j<2;j++)
     if((a>>(2*i+k)&1)&&(b>>(2*k+j)&1)&&(c>>(2*j+i)&1))alive[id]=true;
 }
 vector<A> ext[4096];
 {ifstream nf("F639_REAL_VISIBLE_CLUSTER_ROW_EXTENSIONS.tsv");for(int s,k;nf>>s>>k;){
    A e{{},60000,uint8_t(k)};if(k<0||k>8)return 7;
    for(int i=0;i<k;i++){int j;nf>>j;e.row[i]=j;}sort(e.row.begin(),e.row.begin()+e.size);ext[s].push_back(e);
 }}
 queue<int> bf;bf.push(4095);bool seen[4096]={};seen[4095]=true;
 vector<int> states;
 while(!bf.empty()){
   int id=bf.front();bf.pop();states.push_back(id);
   int a=id>>8,b=id>>4&15,c=id&15;
   unordered_map<U,A,H> uniq;uniq.reserve(16000);
   for(int mask=0;mask<8;mask++){
    int x=(mask>>2)&1,y=(mask>>1)&1,z=mask&1;
    int ca=2*x+y,cb=2*y+z,cc=2*z+x;
    for(int ti=0;ti<nt;ti++){
      A r{{},uint16_t(mask*nt+ti),0};
      for(auto&f:T[ti]){
         int x=L[0][ca][a][f[0]],y=L[1][cb][b][f[1]],z=L[2][cc][c][f[2]];
         int ns=(x<<8)|(y<<4)|z;
         if(alive[ns])r.row[r.size++]=ns;
      }
      sort(r.row.begin(),r.row.begin()+r.size);
      U h=0;for(int k=0;k<r.size;k++)h=(h<<12)|r.row[k];
      uniq.emplace(h,r);
    }
   }
   for(auto&r:ext[id]){U h=0;for(int k=0;k<r.size;k++)h=(h<<12)|r.row[k];uniq[h]=r;}
   for(auto &[key,r]:uniq){
      menus[id].push_back(r);
      for(int j=0;j<r.size;j++){int ns=r.row[j];if(!seen[ns]){seen[ns]=true;bf.push(ns);}}
   }
 }
 int rowcount=0,maxrows=0;
 for(int s:states){rowcount+=menus[s].size();maxrows=max(maxrows,int(menus[s].size()));}
 cerr<<"states "<<states.size()<<" rows "<<rowcount<<" maxrows "<<maxrows<<endl;
 vector<double> v(4096,0),nxt(4096,0);
 for(int s:states)v[s]=1;
 vector<int> pi(4096,-1);
 cout.precision(17);
 for(int d=1;d<=rounds;d++){
    for(int s:states){auto &M=menus[s]; double best=1e300;int arg=-1;
      for(int j=0;j<int(M.size());j++){
        double p=0;for(int k=0;k<M[j].size;k++)p+=v[M[j].row[k]];
        if(p<best-1e-14){best=p;arg=j;}
      }
      nxt[s]=best;pi[s]=arg;
    }
    double sc=nxt[4095];
    if(d==1||d==10||d%20==0)cout<<"depth "<<d<<" root scale "<<sc<<" exponent "<<log2(sc)<<endl;
    for(int s:states)nxt[s]/=sc;
    v.swap(nxt);
 }
 ofstream f("F640_ADAPTIVE_GHOST_EXTENDED_OPT_POLICY.tsv");
 for(int s:states){
    auto &r=menus[s][pi[s]];
    f<<s<<" "<<r.choice/nt<<" "<<r.choice%nt<<" "<<int(r.size);
    for(int j=0;j<r.size;j++)f<<" "<<r.row[j];
    f<<endl;
 }
}
