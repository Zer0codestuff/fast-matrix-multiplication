#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <set>
#include <unordered_set>
#include <tuple>
#include <fstream>
using namespace std;
using T = array<uint16_t,3>;
using State=vector<T>;
using P = tuple<int,int,int>;
using Rng = mt19937_64;
bool active(const T& t){return t[0]&&t[1]&&t[2];}
State normalize(State Z) {
  Z.erase(remove_if(Z.begin(),Z.end(),[](const T& t){return !active(t);}),Z.end());
  sort(Z.begin(),Z.end());State W;
  for(const T &t:Z){if(!W.empty()&&W.back()==t)W.pop_back();else W.push_back(t);}
  return W;
}
State plus_move(const State& X,int i,int j,int a,int b,bool flip=false){
   int c=3-a-b;T x=X[i],y=X[j];
   State W;W.reserve(X.size()+1);
   for(int k=0;k<int(X.size());k++)if(k!=i&&k!=j)W.push_back(X[k]);
   T p=x,q=y,r=x;p[b]^=y[b];q[a]^=x[a];r[b]=y[b];r[c]^=y[c];
   W.push_back(p);W.push_back(q);W.push_back(r);
   return normalize(W);
}
vector<P> flips(const State& S) {
  vector<P> a;
  for(int d=0;d<3;d++)for(int i=0;i<int(S.size());i++)for(int j=i+1;j<int(S.size());j++)
   if(S[i][d]==S[j][d])a.emplace_back(i,j,d);
  return a;
}
State seed(){
  const int a[7]={9,12,1,8,3,5,10}, b[7]={9,1,10,5,8,3,12}, c[7]={9,12,10,5,3,8,1};
  State W;
  for(int h=0;h<3;h++)for(int j=0;j<7;j++){
    int u=c[j];if(h==1)u<<=4;else if(h==2)u|=u<<4;
    W.push_back({uint16_t(a[j]<<(4*h)),uint16_t(b[j]<<(4*h)),uint16_t(u)});
  }
  return normalize(W);
}
bool prove(const State& S){
  array<array<int,12>,12> O{},E{};
  for(const auto &[u,v,w]:S)for(int a=0;a<12;a++)if(u>>a&1)for(int b=0;b<12;b++)if(v>>b&1)O[a][b]^=w;
  for(int g=0;g<3;g++)for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<2;k++){
     int q=1<<(2*i+k);if(g==1)q<<=4;else if(g==2)q|=q<<4;
     E[4*g+2*i+j][4*g+2*j+k]=q;
  }
  return O==E;
}
uint64_t Hash(const State& v){
 uint64_t H=12361;
 for(const auto& [a,b,c]:v) H=(H^(uint64_t(a)|uint64_t(b)<<12|uint64_t(c)<<24))*0xd6e8feb86659fd93ULL;
 return H;
}
int main(int argc,char**argv){
   Rng rng(argc>1?stoull(argv[1]):199433);
   int rounds=argc>2?atoi(argv[2]):20000, H=argc>3?atoi(argv[3]):23;
   State Z=seed();if(!prove(Z)){cerr<<"seed discrepancy";return 1;}
   vector<State> Seeds{Z};unordered_set<uint64_t> seen{Hash(Z)};
   int best=Z.size(),total=0,numMix=0;auto mixed=[](const T&t){for(int i=0;i<2;i++)if((bool(t[i]&15)+bool(t[i]&240)+bool(t[i]&3840))>1)return true;return false;};
   for(int trial=0;trial<rounds;trial++){
      State W=Seeds[rng()%Seeds.size()],Prev;unordered_set<uint64_t> now{Hash(W)};
      for(int ite=0;ite<128;ite++){
          auto f=flips(W);State V;
          if(W.size()<H && (f.empty()||rng()%4==0)){
            int a=rng()%3,b=(a+1+rng()%2)%3,i=rng()%W.size(),j=rng()%W.size();
            if(i==j)continue;
            bool special = false;
            if(W.size()==21 && rng()%2==0){
              for(int tries=0;tries<40;tries++){
                int ii=rng()%W.size(),jj=rng()%W.size();if(ii==jj)continue;
                int c=3-a-b;int q=W[ii][c]^W[jj][c];
                if(q && any_of(W.begin(),W.end(),[&](const T&t){return t[c]==q;})){
                    i=ii;j=jj;special=true;break;
                }
              }
            }
            V=plus_move(W,i,j,a,b);
          }else if(!f.empty()){
             for(int t=0;t<3;t++){
               auto[i,j,a]=f[rng()%f.size()];int b=(a+1+rng()%2)%3;
               if(rng()%2)swap(i,j);
               V=plus_move(W,i,j,a,b,true);
               if(V!=Prev && V!=W && !now.count(Hash(V)))break;
             }
          }
          if(V.empty()||V.size()>H||V==W||!now.insert(Hash(V)).second)continue;
          if((++total)%50000==0&&!prove(V)){cerr<<"move discrepancy";return 3;}
          Prev=W;W=V;
          if(int(W.size())<=21){
             auto key=Hash(W);
             if(seen.insert(key).second){Seeds.push_back(W);if(any_of(W.begin(),W.end(),mixed))numMix++;}
             if(int(W.size())<best){
                best=W.size();
                if(!prove(W)) return 4;
                ofstream out("scout-D1052-three-MM2-rank"+to_string(best)+"-F2.seed");
                for(auto& q:W)out<<q[0]<<' '<<q[1]<<' '<<q[2]<<'\n';
                cerr<<"FOUND rank "<<best<<" trial "<<trial<<" total "<<total<<endl;
                return 0;
             }
          }
      }
      if(trial%2000==0)cerr<<"trial "<<trial<<" states "<<Seeds.size()<<" moves "<<total<<" best "<<best<<" mixed21 "<<numMix<<endl;
   }
   cerr<<"final "<<rounds<<" states "<<Seeds.size()<<" moves "<<total<<" best "<<best<<" mixed21 "<<numMix<<endl;
}
