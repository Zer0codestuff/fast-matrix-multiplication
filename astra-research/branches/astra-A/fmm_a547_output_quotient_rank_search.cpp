#include <cassert>

#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <unordered_set>
#include <vector>
#include <chrono>
using U=uint32_t; using V=uint64_t;using Term=std::array<U,3>;using State=std::vector<Term>;
struct F {int a,b,k,dir;bool reduce,cross;};
V hash0(V z){z^=z>>30;z*=0xbf58476d1ce4e5b9ull;z^=z>>27;z*=0x94d049bb133111ebull;return z^(z>>31);}
V hash(State const&t){V x=0;for(auto&r:t)x^=hash0(V(r[0])*0xf7318c319ull+V(r[1])*0x1731375d561ull+V(r[2])*0x311103935bbdull);return x;}
int card(Term const&a,Term const&b){return (a[0]==b[0])+(a[1]==b[1])+(a[2]==b[2]);}
int block(U u){if(!u)return -2;int i=__builtin_ctz(u)/6,j=(31-__builtin_clz(u))/6;return i==j?i:-1;}
int mixed(State const& A){int s=0;for(auto&t:A)s+=(block(t[0])==-1)+(block(t[2])==-1);return s;}
void reduce(State &A){
 bool again=true;while(again){again=false;for(unsigned i=0;i<A.size();i++){
  if(!A[i][0]||!A[i][1]||!A[i][2]){A[i]=A.back();A.pop_back();again=true;break;}
  for(unsigned j=i+1;j<A.size();j++)if(card(A[i],A[j])>=2){int k=0;while(k<3&&A[i][k]==A[j][k])k++;if(k==3){A[j]=A.back();A.pop_back();A[i]=A.back();A.pop_back();}else{A[i][k]^=A[j][k];A[j]=A.back();A.pop_back();}again=true;break;}
  if(again)break;
 }}
}
std::pair<Term,Term>flip_ab(Term a,Term b,int k,int dir){
 int i=(k+1)%3,j=(k+2)%3;if(dir)std::swap(i,j);a[j]^=b[j];b[i]^=a[i];return {a,b};
}
State flip(State A,F f){auto [a,b]=flip_ab(A[f.a],A[f.b],f.k,f.dir);A[f.a]=a;A[f.b]=b;reduce(A);return A;}
State plus(State A,int i,int j,int k,int dir){int p=(k+1)%3,q=(k+2)%3;if(dir)std::swap(p,q);Term r=A[i];r[k]^=A[j][k];r[q]=A[j][q];A[i][q]^=A[j][q];A[j][p]^=A[i][p];A.push_back(r);reduce(A);return A;}
std::vector<F> flippable(State const&A){
 std::vector<F>Q;auto n=A.size();
 for(unsigned a=0;a<n;a++)for(unsigned b=a+1;b<n;b++)for(int k=0;k<3;k++)if(A[a][k]==A[b][k]){
  bool cross=block(A[a][0])!=block(A[b][0])||block(A[a][2])!=block(A[b][2]);
  for(int dir=0;dir<2;dir++){
   auto[p,q]=flip_ab(A[a],A[b],k,dir);bool merge=card(p,q)>=2||!p[0]||!p[1]||!p[2]||!q[0]||!q[1]||!q[2];
   if(!merge)for(unsigned j=0;j<n;j++)if(j!=a&&j!=b&&(card(p,A[j])>=2||card(q,A[j])>=2)){merge=true;break;}
   Q.push_back({int(a),int(b),k,dir,merge,cross});
  }
 }
 return Q;
}
int main(int argc,char**argv){
 unsigned n;std::cin>>n;std::vector<State>S(n);std::vector<unsigned>goal(n);for(unsigned i=0;i<n;i++){unsigned k;std::cin>>goal[i]>>k;S[i].resize(k);for(auto&t:S[i])for(auto&x:t)std::cin>>x;reduce(S[i]);}
 auto start=std::chrono::steady_clock::now();unsigned secs=argc>1?atoi(argv[1]):40;V rc=argc>2?strtoull(argv[2],nullptr,10):547;unsigned runs=argc>3?atoi(argv[3]):700;std::mt19937_64 g(rc);unsigned steps=0,rounds=0,nat=0,crossed=0,pp=0,fp=0,merge=0,anti=0;
 auto report=[](State const&X,std::string k,unsigned i){std::cout<<k<<" "<<i<<" "<<X.size()<<"\n";for(auto t:X)std::cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";std::cout.flush();};
 auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 std::vector<std::vector<State>>Pool(n);std::vector<std::unordered_set<V>>Seen(n);std::vector<int>best(n);for(unsigned i=0;i<n;i++){Pool[i]={S[i]};Seen[i].insert(hash(S[i]));best[i]=S[i].size();if(S[i].size()<=goal[i]){report(S[i],"WIN",i);return 0;}}
 for(unsigned r=0;r<runs&&elapsed()<secs;r++){
  ++rounds;unsigned k0=(r<4*n)?(r%n):g()%n;auto&pool=Pool[k0];auto&seen=Seen[k0];State X=pool[g()%pool.size()];unsigned s0=2+g()%7,cap=goal[k0]+5;
  if(r%5==1||pool.size()==1){unsigned t=g()%X.size(),q=(t+1+g()%(X.size()-1))%X.size(),dir=g()%2;if(X.size()<cap){X=plus(X,t,q,g()%3,dir);pp++;}}
  std::array<V,12>prev{};unsigned last=0;
  for(unsigned s=0;s<130;s++){
   if(!(steps%1024)&&elapsed()>secs)break;++steps;auto h=hash(X);prev[last++%prev.size()]=h;
   if(X.size()<=goal[k0]){report(X,"WIN",k0);std::cout<<"DONE "<<rounds<<" "<<steps<<" found elapsed "<<elapsed()<<"\n";return 0;}
   if(X.size()<=unsigned(best[k0])&&seen.insert(h).second){nat++;if(X.size()<unsigned(best[k0])){best[k0]=X.size();report(X,"BETTER",k0);}if(pool.size()<220)pool.push_back(X);else pool[1+g()%(pool.size()-1)]=X;}
   auto ff=flippable(X);int R0=-1;unsigned score=0;
   for(int t=0;t<std::min(16,(int)ff.size());++t){unsigned k=g()%ff.size();F f=ff[k];if(f.reduce&&s<s0&&g()%8)continue;unsigned sb=3;if(f.reduce&&s>=s0)sb+=X.size()>(unsigned)best[k0]?31:65;sb+=g()%22;if(sb<score)continue;auto Y=flip(X,f);auto z=hash(Y);if(std::find(prev.begin(),prev.end(),z)!=prev.end()){anti++;continue;}score=sb;R0=k;}
   if(X.size()<cap&&(R0<0||g()%((s<s0)?6:14)==0)){
    bool did=false;for(unsigned tries=0;tries<15;tries++){unsigned i=g()%X.size(),j=g()%X.size(),k=g()%3;if(i==j)continue;auto Y=plus(X,i,j,k,g()%2);if(Y.size()>cap)continue;auto z=hash(Y);if(std::find(prev.begin(),prev.end(),z)!=prev.end())continue;X=std::move(Y);pp++;did=true;break;}if(did)continue;
   }
   if(R0<0)break;
   auto Y=flip(X,ff[R0]);if(Y.size()<X.size())merge++;fp++;X=std::move(Y);
  }
 }
 std::cout<<"DONE "<<rounds<<" "<<steps<<" new "<<nat<<" plus "<<pp<<" flip "<<fp<<" merge "<<merge<<" anti "<<anti<<" elapsed "<<elapsed()<<"\n";
}
