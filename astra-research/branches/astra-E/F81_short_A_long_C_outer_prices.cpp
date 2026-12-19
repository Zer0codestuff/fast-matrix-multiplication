#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using ll=long long;using triple=array<int,3>;
struct Term{array<int,3> row,col;array<uint64_t,3> pairs;};
struct Unit{int i,j;};
struct Pat{array<int,3> dims;vector<int> term;vector<array<int,5>> pair;};
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int N,S,dmin,dmax,maxstrip;cin>>N>>S>>dmin>>dmax>>maxstrip;int W=N+1;auto id=[&](int a,int b,int c){return (a*W+b)*W+c;};vector<ll>P(W*W*W),old,newp;
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++)cin>>P[id(a,b,c)];old=P;newp=P;
 auto lookup=[&](triple d){sort(d.begin(),d.end());if(d[2]>N||d[0]==0)return ll(1)<<40;return P[id(d[0],d[1],d[2])];};
 uint64_t cases=0,eligible=0,match_changes=0,g2=0;
 for(int s=0;s<S;s++){
   triple q;int R,L,idx;cin>>q[0]>>q[1]>>q[2]>>R>>L>>idx;vector<Term>T(R);vector<Unit>G(L);vector<int>used(R);
   for(auto&a:T)for(int j=0;j<3;j++)cin>>a.row[j]>>a.col[j]>>a.pairs[j];for(auto&j:G){cin>>j.i>>j.j;assert(!used[j.i]&&!used[j.j]);used[j.i]=used[j.j]=1;}
   for(int a=1;a<(1<<q[0])-1;a++)for(int b=1;b<(1<<q[1])-1;b++)for(int c=1;c<(1<<q[2])-1;c++){
     triple M={a,b,c};vector<int>e(R);vector<array<int,3>> corner(R);bool want=false;triple up={__builtin_popcount(unsigned(a)),__builtin_popcount(unsigned(b)),__builtin_popcount(unsigned(c))};
     for(int i=0;i<R;i++)for(int j=0;j<3;j++){
       int k=(j+1)%3;if((M[j]&T[i].row[j])&&(M[j]&T[i].col[(j+2)%3]))e[i]|=1<<j;
       for(int x=0;x<q[j];x++)if(M[j]>>x&1)for(int y=0;y<q[k];y++)if(M[k]>>y&1)corner[i][j]|=bool(T[i].pairs[j]>>(x*q[k]+y)&1);
     }
     vector<array<int,5>>group;group.reserve(L);
     for(auto &[i,j]:G){int u=e[i],v=e[j];int one=(((u>>2)^(v>>2))&1);int Bmask=0,Cmask=0,BClink=0;
        if(one&&((u|v)&3)==3&&!corner[i][0]){
          want=true;for(int z:{i,j}){int f=e[z];bool cm=!(f&1),bm=!(f&2);Cmask|=cm;Bmask|=bm;BClink|=cm&&bm;
            if(f&4){cm|=!corner[z][2];bm|=!corner[z][1];Cmask|=cm;Bmask|=bm;BClink|=cm&&bm;}
          }
        }else if(one&&((u|v)&3)==3){
          for(int z:{i,j}){int f=e[z];bool cm=!(f&1),bm=!(f&2);Cmask|=cm;Bmask|=bm;BClink|=cm&&bm;
            if(f&4){cm|=!corner[z][2];bm|=!corner[z][1];Cmask|=cm;Bmask|=bm;BClink|=cm&&bm;}}
        }
        if(Cmask||Bmask)g2++;
        group.push_back({u,v,Bmask,Cmask,BClink});
     }
     for(int d=dmin;d<=dmax;d++)for(int k=1;k<=maxstrip&&k<=d-4;k++)for(int w=k;w<=maxstrip&&w<d-1;w++){
        int x=2*d-k,y=2*d-w,z=d;triple dims={q[0]*x+k*up[0],q[1]*y+w*up[1],q[2]*z+up[2]};triple D=dims;sort(D.begin(),D.end());if(D[2]>N)continue;cases++;
        ll r0=(8LL*d*d*d+54LL*d*d+76LL*d+9)/3-4LL*d*(d+1)-6*d-2;
        array<ll,8> term;for(int m=0;m<8;m++)term[m]=lookup({x+k*(m&1),y+w*((m>>1)&1),z+((m>>2)&1)});
        ll a0=0,a1=0;for(int i=0;i<R;i++)if(!used[i])a0+=term[e[i]],a1+=term[e[i]];int H=0;
        for(int i=0;i<L;i++){
           auto[u,v,mb,mc,mbc]=group[i];int u0=u|v;int Kd=2*z+(u>>2)+(v>>2);ll price=lookup({x+k*(u0&1),y+w*((u0>>1)&1),Kd});ll before=min(price,term[u]+term[v]),after=before;
           if(Kd==2*d+1&&(u0&3)==3){
             bool am=!corner[G[i].i][0];int rebate=0;
             if(am)rebate=max(rebate,k*(3*w-1));if(mb)rebate=max(rebate,2*w);if(mc)rebate=max(rebate,d*k);if(mbc)rebate=max(rebate,d*k+2*w);
             before=min(before,r0-rebate);after=before;
             if(am&&mc){eligible++;ll n=r0-2*k*w-d*k;if(n<after){after=n;H++;}}
           }
           a0+=before;a1+=after;
        }
        auto h=id(D[0],D[1],D[2]);if(a0<old[h])old[h]=a0;
        if(a1<newp[h]){newp[h]=a1;cout<<"N "<<dims[0]<<" "<<dims[1]<<" "<<dims[2]<<" "<<idx<<" "<<d<<" "<<k<<" "<<w<<" "<<a<<" "<<b<<" "<<c<<" "<<a0<<" "<<a1<<" "<<H<<"\n";}
        if(a1<a0)match_changes++;
     }
   }
 }
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){auto h=id(a,b,c);if(old[h]<P[h]||newp[h]<P[h])cout<<"D "<<a<<" "<<b<<" "<<c<<" "<<old[h]<<" "<<newp[h]<<"\n";}
 cerr<<"cases "<<cases<<" eligible "<<eligible<<" direct_match "<<match_changes<<" precheck "<<g2<<"\n";
}
