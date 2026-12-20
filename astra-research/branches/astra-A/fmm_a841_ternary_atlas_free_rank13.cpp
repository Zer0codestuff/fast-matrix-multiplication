#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=__uint128_t;using I=uint64_t;
struct V{
 U one=0,two=0;
 bool empty()const{return !(one|two);}
 V operator-()const{return {two,one};}
 V operator+(const V&y)const{
  U a0=~(one|two),b0=~(y.one|y.two);
  return {(one&b0)|(a0&y.one)|(two&y.two),(two&b0)|(a0&y.two)|(one&y.one)};
 }
 V operator-(const V&y)const{return *this+(-y);}
 bool operator==(const V&y)const{return one==y.one&&two==y.two;}
 bool operator<(const V&y)const{return one==y.one?two<y.two:one<y.one;}
 int at(int j)const{return ((one>>j)&1)+2*((two>>j)&1);}
 int high()const{
  U x=one|two;assert(x);
  I hi=I(x>>64);return hi?127-__builtin_clzll(hi):63-__builtin_clzll(I(x));
 }
 V norm()const{return !empty()&&at(high())==2?-*this:*this;}
 V mul(int c)const{return c==0?V{}:c==1?*this:-*this;}
};
struct Sp{
 std::array<V,128>p{};std::vector<int>k;int n=0;
 V red(V x)const{for(int j:k)x=x-p[j].mul(x.at(j));return x;}
 bool push(V x){
  x=red(x);if(x.empty())return false;
  int j=x.high();p[j]=x.norm();k.insert(std::lower_bound(k.begin(),k.end(),j,std::greater<int>()),j);++n;return true;
 }
 std::vector<V> words()const{
  std::vector<V>Q(1);
  for(int j:k){std::size_t n=Q.size();for(size_t i=0;i<n;++i){Q.push_back(Q[i]+p[j]);Q.push_back(Q[i]-p[j]);}}
  return Q;
 }
};
struct DQ{Sp E;V rep;};
void print(V x){
 auto pi=[](U x){std::cout<<I(x>>64)<<':'<<I(x);};pi(x.one);std::cout<<',';pi(x.two);
}
int main(int argc,char**argv){
 int d,e,f,n;std::cin>>d>>e>>f>>n;assert(d*e<128&&n==14);
 int secs=(argc>1?std::stoi(argv[1]):55);
 auto start=std::chrono::steady_clock::now();
 auto timeup=[&]{return std::chrono::steady_clock::now()-start>std::chrono::seconds(secs);};
 auto readV=[](int d){
  V v;
  for(int i=0;i<d;++i){int t;std::cin>>t;t=(t%3+3)%3;if(t==1)v.one|=U(1)<<i;if(t==2)v.two|=U(1)<<i;}
  return v;
 };
 std::vector<std::array<V,3>>T(n);
 for(auto &t:T){t[0]=readV(d);t[1]=readV(e);t[2]=readV(f);}
 auto ab=[&](V x,V y){
  V r;for(int i=0;i<d;++i)if(x.at(i)){
   V v=y.mul(x.at(i));r.one|=v.one<<(i*e);r.two|=v.two<<(i*e);
  }
  return r;
 };
 Sp L;
 for(int k=0;k<f;++k){V y;for(auto u:T)y=y+ab(u[0],u[1]).mul(u[2].at(k));L.push(y);}
 assert(L.n==f&&f==11);
 U mask=(U(1)<<e)-1;
 auto row=[&](V x,int j){return V{(x.one>>(e*j))&mask,(x.two>>(e*j))&mask};};
 auto rowdim=[&](V x,Sp&B){
  for(int i=0;i<d;++i){B.push(row(x,i));if(B.n>2)return;}
 };
 auto W=L.words();std::vector<V>rank2;Sp Z;
 for(V x:W){
  Sp U0;rowdim(x,U0);if(U0.n==1)Z.push(x);else if(U0.n==2)rank2.push_back(x);
 }
 int need=f-Z.n;assert(need>=1);
 std::map<V,DQ>G;
 for(V x:rank2){
  V v=Z.red(x);if(v.empty())continue;
  Sp U0;rowdim(x,U0);assert(U0.n==2);
  V a=U0.p[U0.k[0]],b=U0.p[U0.k[1]];
  std::vector<V>R{a,b,(a+b).norm(),(a-b).norm()};
  for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){
   V u,s;
   std::map<V,std::pair<int,int>>K;
   for(int g=0;g<3;++g)for(int h=0;h<3;++h)K[R[i].mul(g)+R[j].mul(h)]={g,h};
   assert(K.size()==9);
   for(int k=0;k<d;++k){
    auto [g,h]=K.at(row(x,k));
    if(g==1)u.one|=U(1)<<k;if(g==2)u.two|=U(1)<<k;
    if(h==1)s.one|=U(1)<<k;if(h==2)s.two|=U(1)<<k;
   }
   V p=ab(u,R[i]),q=ab(s,R[j]);assert(p+q==x);
   V z=L.red(p);assert(!z.empty()&&z==-L.red(q));
   auto &F=G[z.norm()];F.rep=z.at(z.high())==2?-p:p;F.E.push(v);
  }
 }
 int best0=0;std::vector<V>P;std::map<int,int>dist;
 for(auto&[q,v]:G){P.push_back(q);best0=std::max(best0,v.E.n);++dist[v.E.n];}
 std::cout<<"ternary target "<<L.n<<" vectors "<<W.size()<<" rank2 "<<rank2.size()<<" Z "<<Z.n<<" need "<<need
  <<" productive "<<P.size()<<" largest "<<best0<<"\n";
 std::cout.flush();
 int tested=0,pot=0,queries=0,maxg=0;bool found=(Z.n==f),complete=true;std::vector<V>witness;std::set<std::vector<V>>seen;
 auto test=[&](std::vector<V>F){
  if(found||!complete)return;
  if(timeup()){complete=false;return;}
  std::sort(F.begin(),F.end());if(!seen.insert(F).second)return;
  ++tested;Sp E=Z;std::vector<V>seenrep;int r=F.size()<=1?int(F.size()):2;
  for(V q:F){
   auto t=G.find(q);if(t==G.end())continue;
   seenrep.push_back(t->second.rep);
   for(int j:t->second.E.k)E.push(t->second.E.p[j]);
  }
  maxg=std::max(maxg,E.n-Z.n);
  if(E.n+int(F.size())-r<f)return;
  ++pot;
  for(V q:F){
   auto t=G.find(q);
   if(t!=G.end()){E.push(t->second.rep);continue;}
   ++queries;
   for(V x:W){
    V y=x+q;Sp S;rowdim(y,S);
    if(S.n==1){E.push(y);break;}
   }
  }
  maxg=std::max(maxg,E.n-r-Z.n);
  if(E.n-r>=f){found=true;witness=F;}
 };
 for(V q:P)test({q});
 for(size_t i=0;i<P.size()&&!found&&complete;++i)
  for(size_t j=i+1;j<P.size()&&!found&&complete;++j)
   test({P[i],P[j],(P[i]+P[j]).norm(),(P[i]-P[j]).norm()});
 if(!found&&best0+2>=need)complete=false; // remaining zero/one-productive planes not dismissed.
 std::cout<<"RESULT "<<(found?"found":complete?"no":"unknown")<<" tested "<<tested<<" plausible "<<pot
  <<" affine rank-one queries "<<queries<<" max lower "<<maxg<<"\n";
 if(found){
  Sp E;std::vector<V>D;
  for(V q:W){Sp S;rowdim(q,S);if(S.n==1&&E.push(q))D.push_back(q);}
  for(V g:witness)for(V x:W){V q=x+g;Sp S;rowdim(q,S);if(S.n==1&&E.push(q))D.push_back(q);}
  assert(E.n<=13);for(int j:L.k)assert(E.red(L.p[j]).empty());
  std::cout<<"basis";for(V q:D){std::cout<<' ';print(q);}std::cout<<"\n";
 }
}
