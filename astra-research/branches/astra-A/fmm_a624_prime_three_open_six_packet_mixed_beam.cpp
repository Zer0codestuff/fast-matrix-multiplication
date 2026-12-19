#include <cassert>
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
#include <chrono>
using U=uint32_t;using V=uint64_t;using Term=std::array<V,3>;using State=std::vector<Term>;
struct F{U a,b,k,dir,sg;bool reduce,cross;};
U support(V x){return U(x)|U(x>>32);}
V neg(V x){return (x<<32)|(x>>32);}
V add(V x,V y){
 U a=x,b=x>>32,c=y,d=y>>32;
 return V((a&~(c|d))|(c&~(a|b))|(b&d))|(V((b&~(c|d))|(d&~(a|b))|(a&c))<<32);
}
bool normalneg(V x){U s=support(x);return s&&((s&-s)&U(x>>32));}
V line(V x){return normalneg(x)?neg(x):x;}
void norm(Term&t){for(U k:{0,2})if(normalneg(t[k])){t[k]=neg(t[k]);t[1]=neg(t[1]);}}
int block(V x){U u=support(x);if(!u)return -2;int a=__builtin_ctz(u)/6,b=(31-__builtin_clz(u))/6;return a==b?a:-1;}
U mixed(State const&A){U s=0;for(auto t:A)s+=(block(t[0])==-1)+(block(t[2])==-1)+(block(t[0])!=block(t[2]));return s;}
V hash0(V z){z^=z>>30;z*=0xbf58476d1ce4e5b9ull;z^=z>>27;z*=0x94d049bb133111ebull;return z^(z>>31);}
V hash(State const&t){V x=0;for(auto&r:t)x^=hash0(r[0]*0xf7318c319ull+r[1]*0x1731375d561ull+r[2]*0x311103935bbdull);return x;}
unsigned card(Term const&a,Term const&b){return (line(a[0])==line(b[0]))+(line(a[1])==line(b[1]))+(line(a[2])==line(b[2]));}
void reduce(State&A){
 bool again=true;
 while(again){again=false;for(U i=0;i<A.size();i++){
  if(!A[i][0]||!A[i][1]||!A[i][2]){A[i]=A.back();A.pop_back();again=true;break;}
  norm(A[i]);
  for(U j=i+1;j<A.size();j++)if(card(A[i],A[j])>=2){
   U k=0;while(k<3&&line(A[i][k])==line(A[j][k]))k++;if(k==3)k=1;
   V x=A[j][k];for(U a=0;a<3;a++)if(a!=k&&A[i][a]!=A[j][a])x=neg(x);
   A[i][k]=add(A[i][k],x);A[j]=A.back();A.pop_back();again=true;break;
  }
  if(again)break;
 }}
}
std::pair<Term,Term>flip_ab(Term a,Term b,int k,int dir,int sg){
 int i=(k+1)%3,j=(k+2)%3;if(dir)std::swap(i,j);
 assert(line(a[k])==line(b[k]));
 if(a[k]!=b[k]){b[k]=neg(b[k]);b[i]=neg(b[i]);}
 a[j]=add(a[j],sg?b[j]:neg(b[j]));b[i]=add(b[i],sg?neg(a[i]):a[i]);
 norm(a);norm(b);return {a,b};
}
State flip(State A,F f){auto [a,b]=flip_ab(A[f.a],A[f.b],f.k,f.dir,f.sg);A[f.a]=a;A[f.b]=b;reduce(A);return A;}
State plus(State A,U a,U b,U k,U dir,U sg){
 U i=(k+1)%3,j=(k+2)%3;if(dir)std::swap(i,j);
 Term t=A[a];t[k]=add(A[a][k],A[b][k]);if(sg)t[k]=neg(t[k]);t[j]=A[b][j];
 A[a][j]=add(A[a][j],sg?A[b][j]:neg(A[b][j]));A[b][i]=add(A[b][i],sg?A[a][i]:neg(A[a][i]));A.push_back(t);reduce(A);return A;
}
std::vector<F> flippable(State const&A){
 std::vector<F>Q;U n=A.size();
 for(U a=0;a<n;a++)for(U b=a+1;b<n;b++)for(U k=0;k<3;k++)if(line(A[a][k])==line(A[b][k])){
  bool cross=block(A[a][0])!=block(A[b][0])||block(A[a][2])!=block(A[b][2]);
  for(U d=0;d<2;d++)for(U s=0;s<2;s++){
   auto[p,q]=flip_ab(A[a],A[b],k,d,s);bool merge=card(p,q)>=2||!p[0]||!p[1]||!p[2]||!q[0]||!q[1]||!q[2];
   if(!merge)for(U j=0;j<n;j++)if(j!=a&&j!=b&&(card(p,A[j])>=2||card(q,A[j])>=2)){merge=true;break;}
   Q.push_back({a,b,k,d,s,merge,cross});
  }
 }
 return Q;
}
int main(int argc,char**argv){
 U N;std::cin>>N;std::vector<State>S(N);for(auto&Y:S){U n;std::cin>>n;Y.resize(n);for(auto&t:Y)for(auto&x:t)std::cin>>x;reduce(Y);assert(Y.size()==24);}
 auto start=std::chrono::steady_clock::now();unsigned secs=argc>1?atoi(argv[1]):40;V rc=argc>2?strtoull(argv[2],nullptr,10):624;U runs=argc>3?atoi(argv[3]):700;U cap=argc>4?atoi(argv[4]):29;
 std::mt19937_64 g(rc);std::array<std::vector<State>,7>pool;std::array<std::unordered_set<V>,7>seen;unsigned steps=0,rounds=0,nat=0,pp=0,fp=0,merge=0,anti=0;std::array<unsigned,7>best={};std::array<State,7>bs;std::array<unsigned,7>cnt={};
 auto report=[](State const&X,std::string k){std::cout<<k<<" "<<X.size()<<"\n";for(auto t:X)std::cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";std::cout.flush();};
 auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 for(U r=0;r<runs&&elapsed()<secs;r++){
  ++rounds;State X=S[r%S.size()];U s0=2+g()%8;
  if(r%5==1||r%5==2){for(U tries=0;tries<8;tries++){U k=g()%(pool.size()-1);if(!pool[k].empty()){X=pool[k][g()%pool[k].size()];s0=g()%5;break;}}}
  if(X.size()==24&&!mixed(X))for(U z=0;z<1+r%3;z++){
   U i=g()%X.size(),j=g()%X.size();if(i!=j){X=plus(X,i,j,g()%3,g()%2,g()%2);pp++;}
  }
  std::array<V,16>prev{};U last=0;
  for(U s=0;s<150;s++){
   if(!(steps%256)&&elapsed()>secs)break;++steps;auto h=hash(X);prev[last++%prev.size()]=h;
   if(X.size()<24){report(X,"WIN");std::cout<<"DONE "<<rounds<<" "<<steps<<" found elapsed "<<elapsed()<<"\n";return 0;}
   U n=X.size(),mix=mixed(X);if(n<=30){U k=n-24;++cnt[k];if(mix>best[k]){best[k]=mix;bs[k]=X;if(n<=24)report(X,"NEW_MIXED");}if(mix>0&&seen[k].insert(h).second){nat++;if(pool[k].size()<200)pool[k].push_back(X);else pool[k][g()%pool[k].size()]=X;}}
   auto ff=flippable(X);int R0=-1;unsigned score=0;
   for(U tr=0;tr<std::min(U(22),U(ff.size()));++tr){U k=g()%ff.size();F f=ff[k];if(f.reduce&&s<s0&&g()%8)continue;U sb=f.cross?18:4;if(f.reduce&&s>=s0)sb+=13;sb+=g()%18;auto Y=flip(X,f);auto z=hash(Y);if(std::find(prev.begin(),prev.end(),z)!=prev.end()){anti++;continue;}
    U d=mixed(Y);if(d)sb+=std::min(d*2,22u);else if(mix&&g()%4)continue;if(Y.size()<24){report(Y,"WIN");return 0;}if(sb>score){score=sb;R0=k;}}
   if(X.size()<cap&&(R0<0||g()%((s<s0)?6:16)==0)){
    bool did=false;for(U tries=0;tries<18;tries++){U i=g()%X.size(),j=g()%X.size(),k=g()%3;if(i==j)continue;auto Y=plus(X,i,j,k,g()%2,g()%2);if(Y.size()>cap)continue;auto z=hash(Y);if(std::find(prev.begin(),prev.end(),z)!=prev.end()){anti++;continue;}X=std::move(Y);pp++;did=true;break;}if(did)continue;
   }
   if(R0<0)break;
   auto Y=flip(X,ff[R0]);if(Y.size()<X.size())merge++;fp++;X=std::move(Y);
  }
 }
 std::cout<<"DONE "<<rounds<<" "<<steps<<" new "<<nat<<" plus "<<pp<<" flip "<<fp<<" merge "<<merge<<" anti "<<anti<<" elapsed "<<elapsed()<<"\n";
 for(U i=0;i<7;i++){std::cout<<"PROFILE "<<i+24<<" visits "<<cnt[i]<<" new "<<seen[i].size()<<" maxmix "<<best[i]<<"\n";if(!bs[i].empty())report(bs[i],"RANK_MAX_MIXED");}
}
