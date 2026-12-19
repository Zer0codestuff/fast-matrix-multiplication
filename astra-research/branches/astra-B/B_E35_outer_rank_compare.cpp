#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using Tri=array<int,3>;
using U=uint64_t;
struct Term{array<U,3> m;Tri rows,cols;};
struct R{int rank=1000000000,id=-1;Tri phys{},high{};vector<array<int,7>> repairs;};
int D[65][65][65],P[65][65][65];
R A[65][65][65],B[65][65][65];
int oldweak(int d,int w){return 2*min(w,d)+int(w>=d);}
int e35(int d){int n=2*d+1;return(2*n*n*n+21*n*n+28*n-33)/6-4*d*(d+1)-6*d-2;}
int rankL(Tri t){sort(t.begin(),t.end());return D[t[0]][t[1]][t[2]];}
int cross(U support,int ah,int bh,int p,int q){
    if(!ah||!bh)return 0;
    for(int i=0;i<p;i++)if(ah>>i&1){
        if(((support>>(i*q))&((1<<q)-1))&bh)return 1;
    }
    return 0;
}
int main(int argc,char **argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  int n,z0;cin>>n>>z0;int maxouter=argc>1?stoi(argv[1]):5;
  for(int x=1;x<=n;x++)for(int y=x;y<=n;y++)for(int z=y;z<=n;z++)cin>>D[x][y][z];
  for(int x=1;x<=n;x++)for(int y=x;y<=n;y++)for(int z=y;z<=n;z++)cin>>P[x][y][z];
  long long cases=0,local=0;int outer=0;
  for(int id=0;id<z0;id++){
    Tri q;int R0;cin>>q[0]>>q[1]>>q[2]>>R0;vector<Term>T(R0);
    for(auto &t:T)for(int j=0;j<3;j++){
      cin>>t.m[j];int p=q[j],s=q[(j+1)%3];
      for(int a=0;a<p;a++)for(int b=0;b<s;b++)if(t.m[j]>>(a*s+b)&1){t.rows[j]|=1<<a;t.cols[j]|=1<<b;}
    }
    if(*max_element(q.begin(),q.end())>maxouter)continue;
    outer++;vector<pair<int,int>> choices[3];
    for(int j=0;j<3;j++)for(int x=q[j];x<=n;x++)
      for(int h=0;h<(1<<q[j]);h++)if(popcount(unsigned(h))==x%q[j])choices[j].push_back({x,h});
    // Enumerate all balanced placements for these small exact outer stencils.
    for(const auto &[x,hx]:choices[0])for(const auto &[y,hy]:choices[1])for(const auto &[z,hz]:choices[2]){
       Tri X={x,y,z},h={hx,hy,hz},lo={x/q[0],y/q[1],z/q[2]},S=X;sort(S.begin(),S.end());
       // One local E35 candidate requires two equal even native axes and one +1.
       bool possible=false;
       for(int a=0;a<3;a++)for(int u=lo[a]+(lo[a]&1);u<=lo[a]+(h[a]!=0);u+=2){
          const int b=(a+1)%3,c=(a+2)%3;
          if(u<8)continue;
          if((lo[b]<=u && u<=lo[b]+(h[b]!=0) && lo[c]<=u+1 && u+1<=lo[c]+(h[c]!=0))||
             (lo[c]<=u && u<=lo[c]+(h[c]!=0) && lo[b]<=u+1 && u+1<=lo[b]+(h[b]!=0))) possible=true;
       }
       if(!possible)continue;cases++;
       int o=0,r=0;vector<array<int,7>> fix;
       for(int p=0;p<R0;p++){
          Term &t=T[p];Tri e;
          for(int j=0;j<3;j++)e[j]=lo[j]+int(bool(t.rows[j]&h[j])&&bool(t.cols[(j+2)%3]&h[j]));
          int R=rankL(e),old=R,newr=R;Tri f=e;sort(f.begin(),f.end());
          if(f[0]>=8&&!(f[0]&1)&&f[1]==f[0]&&f[2]==f[0]+1){
             int d=f[0]/2,k=int(find(e.begin(),e.end(),f[2])-e.begin()),a=(k+1)%3,b=(k+2)%3;
             int outgoing=0,incoming=0;
             if(e[k]>lo[k] && e[a]>lo[a] && !cross(t.m[k],h[k],h[a],q[k],q[a]))outgoing=1;
             if(e[k]>lo[k] && e[b]>lo[b] && !cross(t.m[b],h[b],h[k],q[b],q[k]))incoming=1;
             if(outgoing||incoming){
                local++;
                old=min(old,e35(d)-max(oldweak(d,incoming),oldweak(d,outgoing)));
                newr=min(newr,e35(d)-max(d*outgoing+oldweak(d,incoming),d*incoming+oldweak(d,outgoing)));
                if(newr<R)fix.push_back({p,e[0],e[1],e[2],outgoing,incoming,newr});
             }
          }
          o+=old;r+=newr;
       }
       R& aa=A[S[0]][S[1]][S[2]],&bb=B[S[0]][S[1]][S[2]];
       if(o<aa.rank)aa={o,id,X,h,{}};
       if(r<min(P[S[0]][S[1]][S[2]],bb.rank))bb={r,id,X,h,move(fix)};
    }
  }
  cerr<<"outer "<<outer<<" shape placements "<<cases<<" local usable band cases "<<local<<"\n";
  for(int x=1;x<=n;x++)for(int y=x;y<=n;y++)for(int z=y;z<=n;z++){
    R& a=A[x][y][z],&b=B[x][y][z];int old=min(a.rank,P[x][y][z]);
    if(b.rank>=old)continue;
    cout<<x<<' '<<y<<' '<<z<<' '<<old<<' '<<b.rank<<' '<<b.id;
    for(int u:b.phys)cout<<' '<<u;for(int u:b.high)cout<<' '<<u;cout<<' '<<b.repairs.size();
    for(const auto &q:b.repairs)for(int u:q)cout<<' '<<u;cout<<"\n";
  }
}
