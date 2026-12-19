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
 int n;std::cin>>n;State seed(n);for(auto&t:seed)for(auto&x:t)std::cin>>x;assert(n==60);auto start=std::chrono::steady_clock::now();unsigned secs=argc>1?atoi(argv[1]):40;V rc=argc>2?strtoull(argv[2],nullptr,10):474;unsigned runs=argc>3?atoi(argv[3]):700;std::mt19937_64 g(rc);std::vector<State>pool={seed};std::unordered_set<V>seen={hash(seed)};unsigned best=60,maxmix=0,step=0,done=0,plus60=0,plus61=0,reduce61=0,reduce62=0;
 auto report=[](State const&X,std::string k){std::cout<<k<<" "<<X.size()<<"\n";for(auto t:X)std::cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";std::cout.flush();};
 auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 for(unsigned r=0;r<runs;r++){
  if(elapsed()>secs)break;++done;
  State X=(r%3==0)?seed:pool[g()%pool.size()];int i=0,j=0;
  if(r%3==0){const unsigned t=g()%15,p=g()%4,q=(p+1+g()%3)%4;X=plus(X,p*15+t,q*15+t,1,(g()%2));++plus60;
   if(r%5==0&&X.size()==61){unsigned P=6-p-q;unsigned h=0;while(h==p||h==q)++h;unsigned k=P-h;assert(h<4&&k<4&&h!=k);X=plus(X,h*15+t,k*15+t,1,(g()%2));++plus61;}
  }else if(X.size()==60){for(unsigned try0=0;try0<32;try0++){i=g()%X.size();j=g()%X.size();if(i!=j && block(X[i][0])!=block(X[j][0]))break;}if(i!=j){X=plus(X,i,j,1,g()%2);++plus60;}}
  unsigned stall=0;V prev=0;
  for(unsigned s=0;s<300;s++){
   if(step%256==0&&elapsed()>secs)break;++step;
   if(X.size()<best){best=X.size();report(X,"WIN");std::cout<<"DONE "<<done<<" "<<step<<" found elapsed "<<elapsed()<<"\n";return 0;}
   auto h=hash(X);const unsigned z=mixed(X);
   if(X.size()==60&&z&&seen.insert(h).second){if(pool.size()<1500)pool.push_back(X);else pool[1+g()%(pool.size()-1)]=X;if(z>maxmix){maxmix=z;std::cout<<"new maxmix "<<z<<" at "<<step<<" pool "<<pool.size()<<"\n";}}
   auto F=flippable(X);if(F.empty())break;
   std::vector<int>reduce,cross;
   for(unsigned j=0;j<F.size();j++){if(F[j].reduce)reduce.push_back(j);else if(F[j].cross)cross.push_back(j);}
   if(!reduce.empty()){
    auto f=F[reduce[g()%reduce.size()]];auto W=flip(X,f);if(X.size()==61&&W.size()<61)reduce61++;if(X.size()==62&&W.size()<62)reduce62++;X=std::move(W);stall=0;continue;
   }
   if(X.size()<62&&stall>20&&g()%8==0){i=g()%X.size();j=g()%X.size();if(i!=j){X=plus(X,i,j,g()%3,g()%2);if(X.size()==62)++plus61;else ++plus60;stall=0;continue;}}
   auto f=(cross.size()&&g()%3)?F[cross[g()%cross.size()]]:F[g()%F.size()];auto W=flip(X,f);V h1=hash(W);if(h1==prev){f=F[g()%F.size()];W=flip(X,f);}prev=h;X=std::move(W);stall++;
  }
 }
 std::cout<<"DONE "<<done<<" "<<step<<" seen "<<seen.size()<<" pool "<<pool.size()<<" maxmix "<<maxmix<<" plus60 "<<plus60<<" plus61 "<<plus61<<" reduce61 "<<reduce61<<" reduce62 "<<reduce62<<" elapsed "<<elapsed()<<"\n";
 if(pool.size()>1){std::sort(pool.begin()+1,pool.end(),[](auto&x,auto&y){return mixed(x)>mixed(y);});report(pool[1],"ALTERNATIVE");}
}
