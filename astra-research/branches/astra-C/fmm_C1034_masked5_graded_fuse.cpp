#include <array>
#include <vector>
#include <set>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <random>
#include <string>

using namespace std;
using Row=array<int,14>;
struct State { int v[3][10][14]{}; };
int d[3]={9,10,4},P,iv[1010];
struct Con{int a[3],w,b;};
vector<Con> cc;
vector<int> groups[3][10];
mt19937 rng;
int m(int x){ x%=P; return x<0?x+P:x;}
int randn(int n){return rng()%n;}
int base[15][3][10]={};
int A[]={12,13,14,15,21,22,23,24,25},B[]={11,12,21,22,31,32,41,42,51,52},C[]={11,12,21,22};
int setup(array<int,6> w) {
  cc.clear();
  for(auto &g:groups) for(auto &h:g) h.clear();
  int badInit=0;
  for(int i=0;i<9;i++)for(int j=0;j<10;j++)for(int k=0;k<4;k++){
    int a=A[i],b=B[j],c=C[k];
    int s1=a%10==1?0:w[a%10],s2=b/10==1?0:w[b/10];
    int e=w[0]*(a/10-c/10)+w[1]*(b%10-c%10)+s1-s2;
    if(e>0)continue;
    int y=(a%10==b/10 && a/10==c/10 && b%10==c%10),u=0;
    for(int z=0;z<15;z++)u+=base[z][0][i]*base[z][1][j]*base[z][2][k];
    badInit+=m(u)!=y;
    Con q{{i,j,k},e,y};
    for(int l=0;l<3;l++)groups[l][q.a[l]].push_back(cc.size());
    cc.push_back(q);
  }
  return badInit;
}
pair<int,int> score(const State &S) {
  int E=0,Et=0;
  for(auto &q:cc) {
     int z=0;
     for(int j=0;j<14;j++)z+=S.v[0][q.a[0]][j]*S.v[1][q.a[1]][j]*S.v[2][q.a[2]][j];
     if(m(z)!=q.b){ E++;Et+=q.b; }
  }
  return {E,Et};
}
State drop(int z) {
  State S;
  for(int l=0;l<3;l++)for(int c=0;c<d[l];c++)for(int j=0;j<14;j++)S.v[l][c][j]=base[j+(j>=z)][l][c];
  return S;
}
void solve(State &S,int side,int ty,int nr) {
  int e=(side+1)%3,f=(side+2)%3;
  for(int slot=0;slot<d[side];slot++) {
    Row tab[14]={};int bb[14]={};bool piv[14]={};
    vector<int> G=groups[side][slot];
    if(ty)shuffle(G.begin(),G.end(),rng);
    if(ty!=3)stable_partition(G.begin(),G.end(),[&](int i){return ty==2? !cc[i].b: cc[i].b;});
    for(int i:G) {
      auto &q=cc[i]; Row r;int b=q.b;
      for(int j=0;j<14;j++)r[j]=m(S.v[e][q.a[e]][j]*S.v[f][q.a[f]][j]);
      for(int j=0;j<14;j++) if(r[j]){
        if(!piv[j]) {
          int u=iv[r[j]];
          for(int k=j;k<14;k++)tab[j][k]=m(r[k]*u);
          bb[j]=m(b*u);piv[j]=1;break;
        }
        int u=r[j];
        for(int k=j+1;k<14;k++)r[k]=m(r[k]-u*tab[j][k]);
        b=m(b-u*bb[j]);
      }
    }
    int *z=S.v[side][slot];
    for(int j=13;j>=0;j--) {
      if(!piv[j]){
        if(nr>0&&randn(nr)==0) z[j]=randn(P);
      } else {
        int u=bb[j];for(int k=j+1;k<14;k++)u-=tab[j][k]*z[k];
        z[j]=m(u);
      }
    }
  }
}
void perturb(State&S,int mode) {
 int n=1+randn((mode==2)?12:5), term=randn(14);
 for(int j=0;j<n;j++){
    int l=randn(3),c=randn(d[l]),r=mode==1?term:randn(14);
    if(mode==0||mode==1)S.v[l][c][r]=m(S.v[l][c][r]+(randn(2)?1:-1));
    else S.v[l][c][r]=randn(P);
 }
}
void report(const State&S,int run,int t,array<int,6>w,pair<int,int>fit) {
  cout<<"best "<<fit.first<<"/"<<fit.second<<" weights ";for(int a:w)cout<<a<<' ';
  cout<<"scope "<<run<<" it "<<t<<" con "<<cc.size()<<endl;
  ofstream o("C-FMM-1034-width5-p"+to_string(P)+"-best.dat");
  for(int u:w)o<<u<<' ';o<<endl;
  for(int j=0;j<14;j++) {for(int s=0;s<3;s++)for(int c=0;c<d[s];c++)o<<S.v[s][c][j]<<' ';o<<endl;}
}
int main(int argc,char**argv){
  P=atoi(argv[1]);int scopes=atoi(argv[2]),its=atoi(argv[3]),seed=argc>=5?atoi(argv[4]):434;
  rng.seed(seed);for(int x=1;x<P;x++)for(int y=1;y<P;y++)if(x*y%P==1){iv[x]=y;break;}
  ifstream f("C-FMM-1034-init-p"+to_string(P)+".dat");
  for(int j=0;j<15;j++)for(int l=0;l<3;l++)for(int i=0;i<d[l];i++)assert(f>>base[j][l][i]);
  pair<int,int> best={999,999};
  vector<array<int,6>> ws;
  for(int q5=-10;q5<=10;q5++)ws.push_back({0,2,0,3,2,q5});
  for(int h=0;h<2000;h++) {
    int D=5; ws.push_back({randn(5)-2,2*D+randn(5)-2,randn(5)-2,3*D+randn(5)-2,2*D+randn(5)-2,(randn(15)-6)*D+randn(5)-2});}
  set<vector<int>> seen;
  for(int i=0,k=0;i<scopes&&k<int(ws.size());k++){
    auto w=ws[k]; if(setup(w))continue;
    vector<int> kk;for(auto q:cc)kk.push_back(q.a[0]*40+q.a[1]*4+q.a[2]);
    if(!seen.insert(kk).second)continue;
    struct Node {pair<int,int> e; State s;};
    vector<Node> b;pair<int,int> local={999,999};
    for(int t=0;t<its;t++){
      State S;
      if(t<15 || t%31==0) S=drop(t<15?t:randn(15));
      else if(t%13==0||t==15){
        // Fuse the single forbidden coefficient of every earlier 1-error state with a live dyad.
        S=b[randn(b.size())].s;
        for(auto q:cc) {
          if(q.b)continue;
          int defect=0;
          for(int z=0;z<14;z++)defect+=S.v[0][q.a[0]][z]*S.v[1][q.a[1]][z]*S.v[2][q.a[2]][z];
          defect=m(defect);if(!defect)continue;
          for(int z=0;z<14;z++){
            bool supported=true;
            for(int j=0;j<4;j++) if(j!=q.a[2]&&S.v[2][j][z])supported=false;
            int c=S.v[2][q.a[2]][z];if(!c||!supported)continue;
            int a=1+randn(P-1),b=m(-defect*iv[m(a*c)]);
            S.v[0][q.a[0]][z]=m(S.v[0][q.a[0]][z]+a);
            S.v[1][q.a[1]][z]=m(S.v[1][q.a[1]][z]+b);
            break;
          }
          break;
        }
      }
      else { S=b[randn(b.size())].s;if(t%9!=0)perturb(S,randn(3)); }
      int phases[3]={0,1,2};shuffle(phases,phases+3,rng);
      int rounds=t<15?10:4;
      for(int rr=0;rr<rounds;rr++){
        for(int z=0;z<3;z++){
          pair<int,int> s=score(S);if(s<best){best=s;report(S,i,t,w,s);if(!s.first)return 0;}
          if(s<local) local=s;
          int mixed=0;
          for(int j=0;j<14;j++){
            bool Aold=false,Bold=false;
            for(int a:{0,1,2,4,5,6,7})Aold|=S.v[0][a][j]!=0;
            for(int a=0;a<8;a++)Bold|=S.v[1][a][j]!=0;
            mixed+=(Aold&&(S.v[0][3][j]||S.v[0][8][j])) || (Bold&&(S.v[1][8][j]||S.v[1][9][j]));
          }
          if(s.first<=local.first+(mixed>=3?5:3) && (b.size()<65||s<b.back().e)){
            b.push_back({s,S});
            if(b.size()>65){stable_sort(b.begin(),b.end(),[](auto &x,auto &y){return x.e<y.e;});b.resize(33);}
          }
          solve(S,phases[z],rr==0&&t<15?0:randn(4),rr>0 && t%3==0?4:0);
        }
      }
    }
    cout<<"scope "<<i++<<" fit "<<local.first<<"/"<<local.second<<" con "<<cc.size()<<" weights ";for(int a:w)cout<<a<<' ';cout<<endl;
  }
}
