// Exact integer product-preserving rank scout. No floating/modular moves.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>
using V=std::array<short,48>; using T=std::array<V,3>;
const std::array<int,3>d={12,48,16};
std::mt19937_64 gen;
struct Nm { V u{}; int g=0; uint64_t h=0; };
Nm norm(const V&x,int n){
 Nm a; int sign=0;for(int j=0;j<n;++j)if(x[j]){if(!sign)sign=x[j]>0?1:-1;a.g=std::gcd(a.g,std::abs(x[j]));}
 if(a.g){a.g*=sign;a.h=14695981039346656037ULL;
  for(int j=0;j<n;++j){a.u[j]=x[j]/a.g;a.h^=uint64_t(a.u[j]+128);a.h*=1099511628211ULL;}}
 return a;
}
struct P{T x;std::array<Nm,3> z;P(T a):x(a){for(int k=0;k<3;++k)z[k]=norm(x[k],d[k]);}};
bool eq(const P&a,const P&b,int k){return a.z[k].h==b.z[k].h&&a.z[k].u==b.z[k].u;}
bool allowed(const P&t,int bound){for(int k=0;k<3;++k){if(!t.z[k].g)continue;for(int j=0;j<d[k];++j)if(std::abs(t.x[k][j])>bound)return false;}return true;}
void add(V&x,const V&y,int z,int n){for(int i=0;i<n;++i)x[i]=short(x[i]+int(y[i])*z);}
void mul(V&x,int z,int n){for(int i=0;i<n;++i)x[i]=short(int(x[i])*z);}
bool active(const P&a){return a.z[0].g&&a.z[1].g&&a.z[2].g;}
void cleanup(std::vector<P>&A,int bound){
 for(size_t i=0;i<A.size();){if(!active(A[i])){A[i]=A.back();A.pop_back();}else ++i;}
 while(true){bool ch=false;
  for(size_t i=1;i<A.size()&&!ch;++i)for(size_t j=0;j<i&&!ch;++j)for(int k=0;k<3;++k){int a=(k+1)%3,b=(k+2)%3;
   if(!eq(A[i],A[j],a)||!eq(A[i],A[j],b))continue;
   T w=A[j].x;w[a]=A[j].z[a].u;w[b]=A[j].z[b].u;
   mul(w[k],A[j].z[a].g*A[j].z[b].g,d[k]);add(w[k],A[i].x[k],A[i].z[a].g*A[i].z[b].g,d[k]);
   P p(w);if(!allowed(p,bound))continue;
   if(active(p)){A[j]=p;A[i]=A.back();A.pop_back();}
   else{A[i]=A.back();A.pop_back();A[j]=A.back();A.pop_back();}
   ch=true;break;
  }
  if(!ch)return;
 }
}
bool flip(P&a,P&b,int k,int l,int s,int bound){
 assert(eq(a,b,k));int m=3-k-l;T u=a.x,v=b.x;u[k]=a.z[k].u;v[k]=u[k];
 mul(u[l],a.z[k].g,d[l]);mul(v[m],b.z[k].g,d[m]);
 // u_l⊗u_m + v_l⊗v_m = (u_l+s v_l)⊗u_m + v_l⊗(v_m−s u_m)
 add(u[l],v[l],s,d[l]);add(v[m],u[m],-s,d[m]);P p(u),q(v);
 if(!allowed(p,bound)||!allowed(q,bound))return false;
 a=p;b=q;return true;
}

struct B2{std::array<uint64_t,12> z{};};
bool full_mod2(const std::vector<P>&A,int p,int q){
 int D=d[p]*d[q],nb=(D+63)/64;std::array<B2,768>T{};
 for(const auto&Ai:A){B2 L;
  for(int x=0;x<d[p];++x)if(Ai.z[p].u[x]&1)for(int y=0;y<d[q];++y)if(Ai.z[q].u[y]&1) {
   int s=x*d[q]+y;L.z[s/64]^=uint64_t(1)<<(s%64);}
  bool inserted=false;
  for(int g=nb-1;g>=0&&!inserted;--g)while(L.z[g]){
   int s=63-__builtin_clzll(L.z[g])+64*g;if(!T[s].z[g]){T[s]=L;inserted=true;break;}
   for(int u=0;u<=g;++u)L.z[u]^=T[s].z[u];
  }
  if(!inserted)return false;
 }
 return true;
}
uint64_t mix(uint64_t a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;a^=a>>31;return a;}
uint64_t sig(const std::vector<P>&A){uint64_t u=0,v=0;for(auto&t:A){auto g=int(t.z[0].g)*t.z[1].g*t.z[2].g;uint64_t h=mix(t.z[0].h)^mix(t.z[1].h+137)^mix(t.z[2].h+485)^mix(g+7121);u+=h;v^=mix(h);}return mix(u)^mix(v);}
long long tested=0,pased=0,rels=0;
bool probe(std::vector<P>&A,int k,int bound,const std::string&dest){
 int p=(k+1)%3,q=(k+2)%3,D=d[p]*d[q],N=A.size();++tested;
 if(full_mod2(A,p,q))return false;++pased;
 constexpr int P0=257;
 static std::array<int,257> inv{};if(!inv[1]){inv[1]=1;for(int z=2;z<P0;++z)inv[z]=P0-((P0/z)*inv[P0%z])%P0;}
 std::vector<int> piv(D,-1);std::vector<std::vector<int>> M,Y;
 for(int i=0;i<N;++i){std::vector<int> u(D),v(N);v[i]=1;
  for(int a=0;a<d[p];++a)for(int b=0;b<d[q];++b)u[a*d[q]+b]=(P0+A[i].z[p].u[a]*A[i].z[q].u[b])%P0;
  bool done=false;
  for(int t=0;t<D;++t)if(u[t]){
   int j=piv[t],v0=u[t];if(j<0){int w=inv[v0];for(int h=t;h<D;++h)u[h]=u[h]*w%P0;for(int h=0;h<=i;++h)v[h]=v[h]*w%P0;piv[t]=M.size();M.push_back(u);Y.push_back(v);done=true;break;}
   for(int h=t;h<D;++h)if(M[j][h])u[h]=(u[h]+P0*P0-v0*M[j][h])%P0;
   for(int h=0;h<=i;++h)if(Y[j][h])v[h]=(v[h]+P0*P0-v0*Y[j][h])%P0;
  }
  if(done)continue;
  for(int e=1;e<=10;++e){std::vector<int> s(N);for(int j=0;j<=i;++j){int w=(e*v[j])%P0;s[j]=(w<=P0/2?w:w-P0);}if(s[i]!=e)continue;
   if(std::any_of(s.begin(),s.end(),[](int c){return std::abs(c)>30;}))continue;
   std::vector<int> B(D);for(int j=0;j<=i;++j)if(s[j])for(int a=0;a<d[p];++a)if(A[j].z[p].u[a])for(int b=0;b<d[q];++b)B[a*d[q]+b]+=s[j]*A[j].z[p].u[a]*A[j].z[q].u[b];
   if(std::any_of(B.begin(),B.end(),[](int a){return a;}))continue;
   ++rels;
   if(N<=74){std::ofstream f(dest+"-dependence.txt");f<<N<<' '<<k<<' '<<i<<'\n';for(auto a:s)f<<a<<' ';f<<'\n';for(auto&t:A){for(int l=0;l<3;++l)for(int h=0;h<d[l];++h)f<<t.x[l][h]<<' ';f<<'\n';}std::cerr<<"verified rational dyad dependency at "<<N<<" sectors tested "<<tested<<'\n';std::exit(42);}
   std::vector<P> U;
   for(int j=0;j<N;++j)if(j!=i){
    T z=A[j].x;if(s[j]){int K=A[j].z[p].g*A[j].z[q].g,K0=A[i].z[p].g*A[i].z[q].g;
     z[p]=A[j].z[p].u;z[q]=A[j].z[q].u;
     for(int h=0;h<d[k];++h){int w=e*K*z[k][h]-s[j]*K0*A[i].x[k][h];if(w%e||std::abs(w/e)>bound)goto try_later;z[k][h]=w/e;}}
    P t(z);if(active(t))U.push_back(t);
   }
   A=U;cleanup(A,bound);return true;
   try_later:;
  }
 }
 return false;
}
bool ok(const std::vector<P>&v){
 int a[12][48][16]={};for(const P&p:v){const T&t=p.x;
 for(int i=0;i<12;++i)if(t[0][i])for(int j=0;j<48;++j)if(t[1][j])for(int k=0;k<16;++k)if(t[2][k])a[i][j][k]+=int(t[0][i])*t[1][j]*t[2][k];}
 for(int i=0;i<12;++i)for(int j=0;j<48;++j)for(int k=0;k<16;++k)if(a[i][j][k]!=((i%6==j/8)&&(j%8==k/2)&&(k%2==i/6)))return false;
 return true;
}
int ri(int n){return gen()%n;}
std::array<int,4> cost0(const std::vector<P>&A){
 std::array<int,4>s{};int bad=0,ns=0,nz=0,cost=0;
 for(int k=0;k<3;++k){std::unordered_set<uint64_t> seen;
  for(auto&t:A){auto g=t.z[k].g;ns+=std::abs(g)>1;
   if(!seen.insert(t.z[k].h).second)continue;
   int n=0;for(int j=0;j<d[k];++j){n+=t.z[k].u[j]!=0;bad+=std::abs(t.z[k].u[j])>1;}
   cost+=n-1;nz+=n;
  }
 }
 return {cost+ns+bad,cost,ns+bad,nz};
}
void dump(const std::vector<P>&A,std::ostream&out){
 for(auto&t:A){for(int k=0;k<3;++k)for(int i=0;i<d[k];++i)out<<t.x[k][i]<<' ';out<<'\n';}
}
int main(int argc,char**argv){
 assert(argc==8);std::ifstream fs(argv[1]);int n;fs>>n;std::vector<std::vector<P>>pool;
 for(int s=0;s<n;++s){int r;fs>>r;std::vector<P>v;for(int i=0;i<r;++i){T z{};for(int k=0;k<3;++k)for(int h=0;h<d[k];++h)fs>>z[k][h];v.emplace_back(z);}assert(ok(v));pool.push_back(v);}
 int cap=atoi(argv[2]),span=atoi(argv[3]),bound=atoi(argv[4]);long long steps=atoll(argv[5]);gen.seed(atoll(argv[6]));
 assert(bound>0&&bound<12&&pool.size());auto v=pool[0];int best=int(v.size());long long visits[128]={},pl=0,fl=0;std::array<std::vector<std::vector<P>>,2>E;std::unordered_set<uint64_t> seen;long long saved[2]={};int prev=-1;std::unordered_set<uint64_t> seen_cost;
 std::vector<std::pair<std::array<int,4>,std::vector<P>>> arith;
 auto offer=[&](const std::vector<P>&p){auto c=cost0(p);if(!arith.empty()&&arith.size()>=256&&c>=arith.back().first)return;
   if(!seen_cost.insert(sig(p)).second)return;arith.push_back({c,p});std::stable_sort(arith.begin(),arith.end(),[](auto&a,auto&b){return a.first<b.first;});if(arith.size()>256)arith.pop_back();
 };
 for(auto&p:pool)if(p.size()==74)offer(p);
 
 auto pick=[&](){int j=ri(4);if(j<2&&!E[j].empty())return E[j][ri(E[j].size())];return pool[ri(pool.size())];};
 for(long long z=0;z<steps;++z){
  int r=int(v.size());if(r<best){assert(ok(v));best=r;std::cerr<<"found "<<z<<" rank "<<best<<'\n';
    std::ofstream out(std::string(argv[7])+"-"+std::to_string(best)+".txt");out<<r<<'\n';for(auto&t:v){for(int k=0;k<3;++k)for(int i=0;i<d[k];++i)out<<t.x[k][i]<<' ';out<<'\n';}pool.push_back(v); if(best<=73)break;
  }
  if(r>=74&&r<=75&&(r<prev||z%113==0)){int j=r-74;if(seen.insert(sig(v)).second){++saved[j];if(E[j].size()<128)E[j].push_back(v);else E[j][ri(128)]=v;}}
  if(r==74&&(r<prev||z%13==0))offer(v);++visits[r];prev=r;if(z%29==0){int k=ri(3);bool got=false;for(int j=0;j<3&&!got;++j)got=probe(v,(k+j)%3,bound,argv[7]);if(got)continue;}
  if(z%span==0){assert(ok(v));v=pick();r=v.size();}
  std::vector<std::tuple<int,int,int>> F;for(int i=1;i<r;++i)for(int j=0;j<i;++j)for(int k=0;k<3;++k)if(eq(v[i],v[j],k))F.emplace_back(i,j,k);
  bool changed=false;
  if(r<cap&&(F.empty()||ri(8)==0)){
    for(int q=0;q<8&&!changed;++q){int i=ri(r),j=ri(r-1),k=ri(3);if(j>=i)++j;if(eq(v[i],v[j],k))continue;
      T u=v[i].x,w=u;w[k]=v[j].z[k].u;mul(w[k],ri(2)?1:-1,d[k]);add(u[k],w[k],-1,d[k]);
      P a(u),b(w),c=v[j];if(!allowed(a,bound)||!active(a)||!flip(b,c,k,(k+1+ri(2))%3,ri(2)?1:-1,bound))continue;
      v[i]=a;v[j]=c;v.push_back(b);changed=true;++pl;
    }
  }
  if(!changed&&!F.empty()){
    for(int q=0;q<12&&!changed;++q){auto [i,j,k]=F[ri(F.size())];if(ri(2))std::swap(i,j);if(flip(v[i],v[j],k,(k+1+ri(2))%3,ri(2)?1:-1,bound)){changed=true;++fl;}}
  }
  if(changed)cleanup(v,bound);else v=pick();
  if(z%25000==0){
   std::ofstream out(std::string(argv[7])+"-candidate-bank.txt");
   out<<arith.size()<<'\n'; for(auto &[c,p]:arith){for(int a:c)out<<a<<' ';out<<'\n';dump(p,out);}
   std::cerr<<"best arithmetic proxy "<<arith[0].first[0]<<" / kept "<<arith.size()<<'\n';
  }
  if(z%25000==0)std::cerr<<"step "<<z<<" best "<<best<<" plus "<<pl<<" flips "<<fl<<'\n';
 }
 assert(ok(v));std::cerr<<"complete best "<<best<<" plus "<<pl<<" flips "<<fl<<" dyad_tests "<<tested<<" mod2_pass "<<pased<<" exact_rels "<<rels<<" saved "<<saved[0]<<"/"<<saved[1]<<" visits";for(int k=best;k<=cap;++k)std::cerr<<' '<<visits[k];std::cerr<<'\n';
}
