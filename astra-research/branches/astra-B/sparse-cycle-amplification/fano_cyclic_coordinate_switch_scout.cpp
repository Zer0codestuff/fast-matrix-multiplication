#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct State {vector<int>E,P,F,G; array<vector<int>,7>C;array<int,7> L,V;double score=0;};
int main(int argc,char**argv){
 int d=argc>1?atoi(argv[1]):6,n=1<<d;
 int steps=argc>2?atoi(argv[2]):50000,reps=argc>3?atoi(argv[3]):10;
 uint64_t seed=argc>4?strtoull(argv[4],nullptr,10):80221;
 assert(d>=3&&d<=10);
 mt19937_64 rng(seed);
 auto get=[&](int lim){return int(rng()%lim);}; auto u=[&](){return double(rng()>>11)*0x1p-53;};
 auto parity=[](int x){return __builtin_parity((unsigned)x);};
 vector<double> f(16*n+1);for(int i=1;i<(int)f.size();++i)f[i]=i*log2(i);
 int M=0;
 auto cost=[&](const State& s){
    double ans=-4*f[M];
    for(int p:s.P)ans-=3*f[p];
    for(const auto& rr:s.C)for(int v:rr)ans+=f[v];
    return ans;
 };
 auto redo=[&](State& s){
    for(int a=1;a<8;++a){
      s.L[a-1]=s.V[a-1]=0;
      for(int i=0;i<d;++i){s.L[a-1]|=(1-parity(a&s.F[i]))<<i;s.V[a-1]|=parity(a&s.G[i])<<i;}
      s.C[a-1].assign(n,0);
      for(int t=0;t<n;++t)s.C[a-1][(t&s.L[a-1])^(s.E[t]&s.V[a-1])]+=s.P[t];
    }
    s.score=cost(s);
 };
 auto setup=[&](int mode){
    State s; s.E.resize(n);s.P.resize(n,1);s.F.resize(d);s.G.resize(d);
    for(int i=0;i<d;++i){s.F[i]=1+get(7);s.G[i]=1+get(7);if(s.G[i]==s.F[i])s.G[i]=s.F[i]%7+1;}
    for(int t=0;t<n;++t){
      if(mode&2)s.P[t]=get(8);
      if(mode&1)for(int i=0;i<d;++i)s.E[t]|=(((t>>((i+1)%d))&(t>>((i+2)%d)))&1)<<i;
      else s.E[t]=get(n);
    }
    M=0;for(int p:s.P)M+=p;
    redo(s);return s;
 };
 for(int k=0;k<reps;++k){
    State s=setup(k%4);int accepted=0;double best=0;
    for(int j=0;j<steps;++j){
       int t=get(n);double T=max(0.08,4.0*exp(-5.0*j/steps));
       if(j%71==0){
          int i=get(d);int a=s.F[i],b=s.G[i];double old=s.score;
          if(get(2))s.F[i]=1+get(7);else s.G[i]=1+get(7);
          redo(s);
          if(s.score<old && u()>=exp((s.score-old)/T)){s.F[i]=a;s.G[i]=b;redo(s);}
          else ++accepted;
       }else{
         int p=s.P[t],c=s.E[t];if(!p)continue;
         int b=c,mode=j%11==0?16:1;double db=-1e30;
         for(int l=0;l<mode;++l){
           int e=(l==0)?c^(1<<get(d)):get(n);double gain=0;
           for(int a=0;a<7;++a){
             int x=(t&s.L[a])^(c&s.V[a]),y=(t&s.L[a])^(e&s.V[a]);
             if(x!=y){int u=s.C[a][x],v=s.C[a][y];gain+=f[u-p]+f[v+p]-f[u]-f[v];}
           }
           if(gain>db){db=gain;b=e;}
         }
         if(db>=0 || u()<exp(db/T)){
            s.E[t]=b;
            for(int a=0;a<7;++a){
              s.C[a][(t&s.L[a])^(c&s.V[a])]-=p;
              s.C[a][(t&s.L[a])^(b&s.V[a])]+=p;
            }
            s.score+=db;++accepted;
         }
       }
       if(s.score>best+1e-8){
          redo(s);
          if(s.score>best+1e-8){
            cout<<setprecision(17)<<"candidate "<<s.score/M<<" restart "<<k<<" M "<<M<<" step "<<j<<"\n";
            for(int i=0;i<d;++i)cout<<"F,G "<<s.F[i]<<" "<<s.G[i]<<"\n";
            for(int t=0;t<n;++t)cout<<t<<" "<<s.P[t]<<" "<<s.E[t]<<"\n";
            return 0;
          }
       }
    }
    cout<<"d "<<d<<" restart "<<k<<" accepts "<<accepted<<" final "<<cost(s)/M<<"\n";
 }
}
