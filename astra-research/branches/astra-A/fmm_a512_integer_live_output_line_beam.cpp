#include <array>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_set>
#include <vector>
using U=uint64_t;
U h0(U z){z^=z>>30;z*=0xbf58476d1ce4e5b9ull;z^=z>>27;z*=0x94d049bb133111ebull;return z^(z>>31);}
using X=std::array<short,27>;
struct Factor{X x{};U h=0;uint32_t sup=0;int m=0;bool operator==(Factor const&o)const{return h==o.h && x==o.x;}};
struct Term{int c=1;std::array<Factor,3> f;};using S=std::vector<Term>;
int norm(Factor&f){int g=0,sign=1;for(int z:f.x)if(z){if(!g)sign=z<0?-1:1;g=std::gcd(g,std::abs(z));}if(!g){f.sup=f.h=f.m=0;return 0;}g*=sign;f.sup=0;f.h=0;f.m=0;
 for(int i=0;i<27;i++)if(f.x[i]){int z=(f.x[i]/=g);f.sup|=1u<<i;f.h^=h0(59*i+uint32_t(z+27)*371u);f.m=std::max(f.m,std::abs(z));}return g;}
void norm(Term&t){for(auto&f:t.f)t.c*=norm(f);}
U hh(S const&A){U h=0;for(auto&r:A)h^=h0(U(r.c)*0x37a7d618b521ull+r.f[0].h*0xf3b10eadd6e7ull+r.f[1].h*0x53b43e883d73ull+r.f[2].h*0x81d0a6cd9de7ull);return h;}
Factor combine(Factor const&a,int c,Factor const&b,int d){Factor f;for(int i=0;i<27;i++)f.x[i]=a.x[i]*c+b.x[i]*d;return f;}
int block(Factor const&a){auto u=a.sup;if(!u)return -2;int i=__builtin_ctz(u)/6,j=(31-__builtin_clz(u))/6;return i==j?i:-1;}
int mixed(S const&A){int s=0;for(auto&t:A)s+=(block(t.f[0])==-1)+(block(t.f[2])==-1);return s;}
int bridges(S const&A){int k=0;for(auto&t:A){auto a=t.f[0].sup,b=t.f[2].sup;unsigned n=0;for(int i=0;i<4;i++)n+=((a>>(6*i))&63)&&((b>>(6*i))&63);k+=(n>=2);}return k;}
int live(S const&A){
 // Bilinear fingerprints are a heuristic only; exact integer coordinate replay audits saved states.
 std::vector<std::pair<U,U>>H;
 for(auto&t:A){auto&u=t.f[0];auto&w=t.f[2];auto&v=t.f[1];if(block(u)==block(w)&&block(u)>=0)continue;U a[4]={},b[4]={},sx=0,sy=0,diag=0;
  for(int p=0;p<24;p++){unsigned k=p/6;a[k]+=U(int64_t(u.x[p]))*h0(19571+p);b[k]+=U(int64_t(w.x[p]))*h0(117479+p);}
  for(int k=0;k<4;k++){sx+=a[k];sy+=b[k];diag+=a[k]*b[k];}U z=U(int64_t(t.c))*(sx*sy-diag);if(!z)continue;
  bool found=false;for(auto&r:H)if(r.first==v.h){r.second+=z;found=true;break;}if(!found)H.push_back({v.h,z});
 }
 int n=0;for(auto q:H)n+=q.second!=0;return n;
}
void reduce(S&A){
 bool again=true;while(again){again=false;for(unsigned i=0;i<A.size();i++){
  if(!A[i].c){A[i]=A.back();A.pop_back();again=true;break;}
  for(unsigned j=i+1;j<A.size();j++){
   auto&a=A[i];auto&b=A[j];int eq=(a.f[0]==b.f[0])+(a.f[1]==b.f[1])+(a.f[2]==b.f[2]);if(eq<2)continue;
   if(eq==3)a.c+=b.c;else{int k=0;while(a.f[k]==b.f[k])k++;a.f[k]=combine(a.f[k],a.c,b.f[k],b.c);a.c=norm(a.f[k]);}
   A[j]=A.back();A.pop_back();again=true;break;
  }
  if(again)break;
 }}
}
struct F{int a,b,k,t,dir;};
S transform(S A,F f,bool plus){
 int i=(f.k+1)%3,j=(f.k+2)%3;if(f.dir)std::swap(i,j);Term a=A[f.a],b=A[f.b],r=a;
 a.f[j]=combine(a.f[j],1,b.f[j],f.t);b.f[i]=combine(b.f[i],b.c,a.f[i],-f.t*a.c);b.c=1;
 if(plus){r.f[f.k]=combine(A[f.b].f[f.k],1,A[f.a].f[f.k],-1);r.f[j]=A[f.b].f[j];r.c*=f.t;norm(r);A.push_back(r);}
 norm(a);norm(b);A[f.a]=a;A[f.b]=b;reduce(A);return A;
}
std::vector<F> flippable(S const&A){
 std::vector<F>F0;for(unsigned a=0;a<A.size();a++)for(unsigned b=a+1;b<A.size();b++)for(int k=0;k<3;k++)if(A[a].f[k]==A[b].f[k])for(int t:{-1,1})for(int d=0;d<2;d++)F0.push_back({int(a),int(b),k,t,d});return F0;
}
bool allowed(S const&A){for(auto&t:A){if(std::abs(t.c)>16)return false;for(auto&f:t.f)if(f.m>9)return false;}return true;}
int main(int argc,char**argv){
 unsigned N;std::cin>>N;std::vector<S>D(N);for(auto&A:D){unsigned n;std::cin>>n;A.resize(n);for(auto&t:A){std::cin>>t.c;for(auto&f:t.f)for(auto&z:f.x)std::cin>>z;norm(t);}reduce(A);}
 unsigned sec=argc>1?atoi(argv[1]):40;U rc=argc>2?strtoull(argv[2],nullptr,10):509;unsigned run=argc>3?atoi(argv[3]):700;unsigned cap=argc>4?atoi(argv[4]):65;std::mt19937_64 g(rc);auto start=std::chrono::steady_clock::now();auto time=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 std::array<std::vector<S>,7>pool;std::array<std::unordered_set<U>,7>seen;std::array<int,7>best={};std::array<S,7>beststate;std::array<unsigned,7>vis={};unsigned steps=0,rounds=0,nat=0,plus=0,flip=0,merge=0,skips=0;
 auto report=[](S const&A,char const*k){std::cout<<k<<" "<<A.size()<<"\n";for(auto&t:A){std::cout<<t.c;for(auto&f:t.f)for(auto x:f.x)std::cout<<" "<<x;std::cout<<"\n";}std::cout.flush();};
 for(unsigned r=0;r<run&&time()<sec;r++){
  ++rounds;S A=D[r%D.size()];if(r%3){for(unsigned t=0;t<8;t++){unsigned i=g()%pool.size();if(!pool[i].empty()){A=pool[i][g()%pool[i].size()];break;}}}
  std::array<U,8>prev{};unsigned last=0;
  for(unsigned s=0;s<120;s++){
   if(!((++steps)%128)&&time()>sec)break;
   if(A.size()<60){report(A,"WIN");goto finished;}
   unsigned n=A.size(),k=n-60;int mix=mixed(A),h=bridges(A);U j=hh(A);prev[last++%prev.size()]=j;
   if(k<7){vis[k]++;int v=live(A);if(mix&&v){int sc=mix+5*h+6*v;if(sc>best[k]){best[k]=sc;beststate[k]=A;if(k==0)report(A,"NEW_MIXED");}if(seen[k].insert(j).second){nat++;if(pool[k].size()<180)pool[k].push_back(A);else pool[k][g()%pool[k].size()]=A;}}}
   auto Q=flippable(A);S y;int bests=-1;unsigned t0=3+g()%4;
   for(int t=0;t<std::min(7,(int)Q.size());t++){
    auto B=transform(A,Q[g()%Q.size()],false); if(!allowed(B))continue;auto h0=hh(B);if(std::find(prev.begin(),prev.end(),h0)!=prev.end()){skips++;continue;}
    if(B.size()<60){report(B,"WIN");goto finished;}
    int color=live(B);int sc=std::min(50,mixed(B)+4*bridges(B)+6*color)+((n>B.size()&&s>=t0)?20:0)+g()%15;if(!color&&B.size()<=62&&g()%9)continue;if(mix&&!mixed(B)&&g()%4)continue;if(sc>bests){bests=sc;y=std::move(B);}
   }
   if(n<cap&&(bests<0||g()%18==0)){
    bool did=false;for(unsigned t=0;t<12;t++){
     int i=g()%n,j=g()%n;if(i==j)continue;F f{i,j,int(g()%3),(g()%2)?1:-1,int(g()%2)};auto B=transform(A,f,true);if(!allowed(B)||B.size()>cap||B.size()<=n)continue;auto z=hh(B);if(std::find(prev.begin(),prev.end(),z)!=prev.end())continue;A=std::move(B);plus++;did=true;break;
    }if(did)continue;
   }
   if(bests<0)break;
   if(y.size()<n)merge++;++flip;A=std::move(y);
  }
 }
 finished:
 std::cout<<"DONE "<<rounds<<" "<<steps<<" new "<<nat<<" plus "<<plus<<" flip "<<flip<<" merge "<<merge<<" skips "<<skips<<" elapsed "<<time()<<"\n";
 for(unsigned i=0;i<7;i++){std::cout<<"PROFILE "<<i+60<<" visits "<<vis[i]<<" new "<<seen[i].size()<<" best "<<best[i]<<"\n";if(!beststate[i].empty())report(beststate[i],"RANK_MAX_MIXED");}
}
