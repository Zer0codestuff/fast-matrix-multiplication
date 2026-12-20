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
 auto rowdim=[&](V x,Sp&B,int cap=2){
  for(int i=0;i<d;++i){B.push(row(x,i));if(B.n>cap)return;}
 };
 auto W=L.words();std::vector<V>rank2,L3;Sp Z;
 for(V x:W){
  Sp U0;rowdim(x,U0,3);
  if(U0.n==1)Z.push(x);else if(U0.n==2)rank2.push_back(x);
  if(U0.n<=3)L3.push_back(x);
 }
 int need=f-Z.n;assert(need>=3);
 auto fast1=[&](V x){
  V first;
  for(int i=0;i<d;++i){
   V y=row(x,i);if(y.empty())continue;
   if(first.empty())first=y;
   else if(!(first==y)&&!((-first)==y))return false;
  }
  return !first.empty();
 };
 auto rank2split=[&](V x,Sp &U0,auto fn){
  V a=U0.p[U0.k[0]],b=U0.p[U0.k[1]];
  std::vector<V>R{a,b,(a+b).norm(),(a-b).norm()};
  for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){
   V u,s;
   for(int k=0;k<d;++k){
    auto z=row(x,k);int a=0,b=0;bool end=false;
    for(int g=0;g<3&&!end;++g)for(int h=0;h<3;++h)
     if(R[i].mul(g)+R[j].mul(h)==z){a=g;b=h;end=true;break;}
    assert(end);
    if(a==1)u.one|=U(1)<<k;if(a==2)u.two|=U(1)<<k;
    if(b==1)s.one|=U(1)<<k;if(b==2)s.two|=U(1)<<k;
   }
   V p=ab(u,R[i]),q=ab(s,R[j]);assert(p+q==x);fn(p,q);
  }
 };
 auto words=[&](int dim){
  std::vector<V>Q(1);
  for(int i=0;i<dim;++i){int n=Q.size();for(int j=0;j<n;++j){V x=Q[j];Q.push_back(x+V{U(1)<<i,0});Q.push_back(x+V{0,U(1)<<i});}}
  return Q;
 };
 auto DW=words(d),EW=words(e);
 auto rank1split=[&](V x,Sp&U0,auto fn){
  assert(U0.n==1);V v=U0.p[U0.k[0]],u;
  for(int k=0;k<d;++k){V r=row(x,k);if(r==v)u.one|=U(1)<<k;else if(r==-v)u.two|=U(1)<<k;else assert(r.empty());}
  for(V s:DW)if(!s.empty()&&!(s==u))fn(ab(s,v),ab(u-s,v));
  for(V t:EW)if(!t.empty()&&!(t==v))fn(ab(u,t),ab(u,v-t));
 };
 std::map<V,DQ>G;
 for(V x:rank2){
  V v=Z.red(x);if(v.empty())continue;
  Sp U0;rowdim(x,U0);assert(U0.n==2);
  rank2split(x,U0,[&](V p,V q){
   V z=L.red(p);assert(!z.empty()&&z==-L.red(q));
   auto &F=G[z.norm()];F.rep=z.at(z.high())==2?-p:p;F.E.push(v);
  });
 }
 int best0=0;std::vector<V>P;std::map<int,int>dist;
 for(auto&[q,v]:G){P.push_back(q);best0=std::max(best0,v.E.n);++dist[v.E.n];}
 std::cout<<"ternary target "<<L.n<<" vectors "<<W.size()<<" rank2 "<<rank2.size()<<" Z "<<Z.n<<" need "<<need
  <<" productive "<<P.size()<<" largest "<<best0<<"\n";
 std::cout.flush();
 int tested=0,pot=0,queries=0,maxg=0,edge_checks=0;bool found=(Z.n==f),complete=true;
 std::vector<V>witness;std::set<std::vector<V>>seen;std::map<V,V>R0;
 for(auto&[q,v]:G)R0[q]=v.rep;
 auto test=[&](std::vector<V>F,V r0,V r1){
  if(found||!complete)return;
  if(timeup()){complete=false;return;}
  std::sort(F.begin(),F.end());if(!seen.insert(F).second)return;
  ++tested;Sp E=Z;int r=F.size()<=1?int(F.size()):2;
  for(V q:F){
   auto t=G.find(q);if(t==G.end())continue;
   for(int j:t->second.E.k)E.push(t->second.E.p[j]);
  }
  maxg=std::max(maxg,E.n-Z.n);
  if(E.n+int(F.size())-r<f)return;
  ++pot;
  for(V q:F){
   if(R0.contains(q)){E.push(R0.at(q));continue;}
   ++queries;V z;
   for(int i=0;i<3;++i)for(int j=0;j<3;++j){
    V t=r0.mul(i)+r1.mul(j);if(L.red(t)==q){z=t;break;}
   }
   assert(!z.empty());
   V good;
   for(V x:L3){V y=z-x;if(fast1(y)){good=y;break;}}
   R0[q]=good;
   E.push(good);
  }
  maxg=std::max(maxg,E.n-r-Z.n);
  if(E.n-r>=f){found=true;witness=F;}
 };
 for(V q:P)test({q},G.at(q).rep,{});
 for(size_t i=0;i<P.size()&&!found&&complete;++i)
  for(size_t j=i+1;j<P.size()&&!found&&complete;++j)
   test({P[i],P[j],(P[i]+P[j]).norm(),(P[i]-P[j]).norm()},G.at(P[i]).rep,G.at(P[j]).rep);
 for(V g:P){
  if(found||!complete)break;
  if(G.at(g).E.n+2<need)continue;
  V rg=G.at(g).rep;
  auto edge=[&](V x,V y){
   if(found||!complete)return;
   V h=L.red(x).norm(),s=L.red(y).norm();
   if(h.empty()||s.empty()||h==g||s==g||h==s)return;
   V xx=L.red(x)==h?x:-x, yy=L.red(y)==s?y:-y;
   R0[h]=xx;R0[s]=yy;++edge_checks;
   test({g,h,(g+h).norm(),(g-h).norm()},rg,xx);
  };
  for(V m:L3){
   V x=m+rg;Sp B;rowdim(x,B);
   if(B.n==2)rank2split(x,B,edge);
   else if(B.n==1)rank1split(x,B,edge);
   if(found||!complete)break;
  }
 }
 std::cout<<"RESULT "<<(found?"found":complete?"no":"unknown")<<" tested "<<tested<<" plausible "<<pot
  <<" lowrank3 "<<L3.size()<<" edge checks "<<edge_checks<<" affine rank-one queries "<<queries<<" max lower "<<maxg<<"\n";
 if(found){
  Sp E;std::vector<V>D;
  for(V q:W){Sp S;rowdim(q,S);if(S.n==1&&E.push(q))D.push_back(q);}
  for(V g:witness)for(V x:W){V q=x+g;Sp S;rowdim(q,S);if(S.n==1&&E.push(q))D.push_back(q);}
  assert(E.n<=13);for(int j:L.k)assert(E.red(L.p[j]).empty());
  std::cout<<"basis";for(V q:D){std::cout<<' ';print(q);}std::cout<<"\n";
 }
}
