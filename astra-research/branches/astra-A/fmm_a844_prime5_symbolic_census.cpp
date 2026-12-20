#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint64_t;
const U R3=0x3333333333333333ULL,R8=0x8888888888888888ULL;
U ad(U a,U b){U s=a+b, m=((s+R3)&R8)>>3;return s-(m|(m<<2));}
U mu(U a,int k){
 if(k==0)return 0;if(k==1)return a;U b=ad(a,a);
 return k==2?b:k==3?ad(a,b):ad(b,b);
}
int inv(int k){static const int W[]={0,1,3,2,4};return W[k];}
int hi(U x){return (63-__builtin_clzll(x))/4;}
struct V{
 std::array<U,5> w{};
 bool nz()const{for(U x:w)if(x)return true;return false;}
 V operator+(const V&x)const{V y;for(int i=0;i<5;++i)y.w[i]=ad(w[i],x.w[i]);return y;}
 V mul(int k)const{V z;for(int i=0;i<5;++i)z.w[i]=mu(w[i],k);return z;}
 int at(int k)const{return (w[k/16]>>((k%16)*4))&15;}
 int high()const{for(int j=4;j>=0;--j)if(w[j])return 16*j+hi(w[j]);return -1;}
 V norm()const{int i=high();return i<0?*this:mul(inv(at(i)));}
 bool operator<(const V&x)const{return w<x.w;}
 bool operator==(const V&x)const{return w==x.w;}
};
struct Sp{
 std::array<V,80>B{};std::vector<int>k;
 V red(V x)const{for(int j:k)if(x.at(j))x=x+B[j].mul(5-x.at(j));return x;}
 bool push(V x){x=red(x);if(!x.nz())return false;int j=x.high();B[j]=x.norm();k.insert(std::lower_bound(k.begin(),k.end(),j,std::greater<int>()),j);return true;}
 int n()const{return k.size();}
};
struct Rk{
 std::array<U,8>b{};int n=0;
 void add(U u){
  while(u){
   int i=hi(u),c=(u>>(4*i))&15;
   if(!b[i]){b[i]=mu(u,inv(c));++n;return;}u=ad(u,mu(b[i],5-c));
  }
 }
};
struct Fn{Sp D;V rep;std::vector<V>atoms;};
int main(int argc,char**argv){
 int d,e,f,n;std::cin>>d>>e>>f>>n;assert(d==9&&e==8&&f==11&&n==14);
 int secs=(argc>1?std::stoi(argv[1]):65);
 auto start=std::chrono::steady_clock::now();
 auto timeup=[&]{return std::chrono::steady_clock::now()-start>std::chrono::seconds(secs);};
 auto readV=[](int len){
  U r=0;for(int i=0;i<len;++i){int t;std::cin>>t;t=(t%5+5)%5;r|=U(t)<<(i*4);}return r;
 };
 std::vector<std::array<U,3>>T(n);for(auto&t:T){t[0]=readV(d);t[1]=readV(e);t[2]=readV(f);}
 auto ab=[&](U x,U y){
  V z;for(int i=0;i<d;++i)z.w[i/2]|=mu(y,(x>>(i*4))&15)<<(32*(i%2));
  return z;
 };
 std::vector<V>L0(f);Sp L;
 for(int k=0;k<f;++k){for(auto t:T)L0[k]=L0[k]+ab(t[0],t[1]).mul((t[2]>>(k*4))&15);assert(L.push(L0[k]));}
 auto row=[](V x,int i){return (x.w[i/2]>>((i%2)*32))&0xffffffffULL;};
 auto rowdim=[&](V x,int cap){
  Rk B;for(int i=0;i<d;++i){B.add(row(x,i));if(B.n>cap)break;}
  return B;
 };
 auto rank1=[&](V x){
  U y=0;std::array<U,5> W{};
  for(int i=0;i<d;++i){
   U r=row(x,i);if(!r)continue;
   if(!y){y=r;for(int j=1;j<=4;++j)W[j]=mu(r,j);}
   else if(r!=W[1]&&r!=W[2]&&r!=W[3]&&r!=W[4])return false;
  }
  return y!=0;
 };
 int m;std::cin>>m;
 std::set<V>L3set;
 long checks=0;
 for(int t=0;t<m;++t){
  int k;std::cin>>k;
  std::vector<V>W(1);
  for(int j=0;j<k;++j){
   V v;for(int i=0;i<f;++i){int z;std::cin>>z;v=v+L0[i].mul(z);}
   size_t n0=W.size();
   for(size_t i=0;i<n0;++i)for(int c=1;c<5;++c)W.push_back(W[i]+v.mul(c));
  }
  for(V x:W){++checks;if(rowdim(x,3).n<=3)L3set.insert(x);}
 }
 std::vector<V>L3(L3set.begin(),L3set.end()),Z0;std::vector<std::pair<V,Rk>>R2;Sp Z;
 for(V x:L3){
  Rk B=rowdim(x,2);
  if(B.n==1){Z.push(x);Z0.push_back(x);}
  if(B.n==2)R2.push_back({x,B});
 }
 int need=f-Z.n();assert(need>=1);
 std::map<V,Fn>G;
 auto rank2=[&](V x,const Rk&B,auto fn){
  U a=0,b=0;for(U v:B.b)if(v){if(!a)a=v;else b=v;}
  std::array<U,6>R{a,b,ad(a,b),ad(a,mu(b,2)),ad(a,mu(b,3)),ad(a,mu(b,4))};
  for(int i=0;i<6;++i)for(int j=i+1;j<6;++j){
   U u=0,v=0;
   for(int k=0;k<d;++k){
    U r=row(x,k);if(!r)continue;int aa=0,bb=0;bool end=false;
    for(int s=0;s<5&&!end;++s)for(int t=0;t<5;++t)
      if(ad(mu(R[i],s),mu(R[j],t))==r){aa=s;bb=t;end=true;break;}
    assert(end);u|=U(aa)<<(4*k);v|=U(bb)<<(4*k);
   }
   V p=ab(u,R[i]),q=ab(v,R[j]);assert(p+q==x);fn(p,q);
  }
 };
 for(auto&[x,B]:R2){
  V z=Z.red(x);if(!z.nz())continue;
  rank2(x,B,[&](V p,V q){
   V g=L.red(p);assert(g.nz()&&g+L.red(q)==V{});
   int c=inv(g.at(g.high()));g=g.norm();
   auto &H=G[g];H.rep=p.mul(c);
   if(H.D.push(z)){H.atoms.push_back(p.mul(c));H.atoms.push_back(q.mul((5-c)%5));}
  });
 }
 int best0=0;std::vector<V>P;std::map<V,V>known;
 for(auto&[q,v]:G){P.push_back(q);known[q]=v.rep;best0=std::max(best0,v.D.n());}
 std::cout<<"prime5 checked scalar cover points "<<checks<<" lowrank3 exact "<<L3.size()<<" rank2 "<<R2.size()
  <<" zero "<<Z.n()<<" need "<<need<<" productive "<<P.size()<<" largest "<<best0<<"\n";
 std::cout.flush();
 bool found=Z.n()==f,done=true;std::vector<V>Wit;long tested=0,pot=0,qry=0;int best=0;
 std::set<std::vector<V>>seen;
 auto test=[&](std::vector<V>J,V a,V b){
  if(found||!done)return;
  if(timeup()){done=false;return;}
  std::sort(J.begin(),J.end());if(!seen.insert(J).second)return;
  int r=J.size()<=1?int(J.size()):2;Sp E=Z;++tested;
  for(V q:J)if(G.contains(q))for(int j:G.at(q).D.k)E.push(G.at(q).D.B[j]);
  if(E.n()+int(J.size())-r<f)return;
  ++pot;std::vector<V>payload=Z0;
  for(V q:J){
   if(!known.contains(q)){
    V w;
    for(int i=0;i<5;++i)for(int j=0;j<5;++j){V z=a.mul(i)+b.mul(j);if(L.red(z)==q){w=z;break;}}
    assert(w.nz());V res;++qry;
    for(V z:L3){V y=w+z.mul(4);if(rank1(y)){res=y;break;}}
    known[q]=res;
   }
   E.push(known.at(q));
   if(known.at(q).nz())payload.push_back(known.at(q));
   if(G.contains(q))for(V x:G.at(q).atoms)payload.push_back(x);
  }
  best=std::max(best,E.n()-r-Z.n());
  if(E.n()-r>=f){found=true;Sp K;for(V x:payload)if(K.push(x))Wit.push_back(x);
   assert(K.n()<=13);for(int j:L.k)assert(!K.red(L.B[j]).nz());
  }
 };
 for(V q:P)test({q},G.at(q).rep,{});
 for(size_t i=0;i<P.size()&&!found&&done;++i)
  for(size_t j=i+1;j<P.size()&&!found&&done;++j){
   std::vector<V>F0{P[j]};for(int t=0;t<5;++t)F0.push_back((P[i]+P[j].mul(t)).norm());
   test(F0,G.at(P[i]).rep,G.at(P[j]).rep);
  }
 std::cout<<"RESULT "<<(found?"found":done?"no in productive-pair classes":"incomplete")<<" flags "<<tested
  <<" plausible "<<pot<<" lowrank3 queries "<<qry<<" gain "<<best<<"\n";
 if(found){
  std::cout<<"basis\n";for(V x:Wit){for(int i=0;i<d*e;++i)std::cout<<x.at(i)<<' ';std::cout<<"\n";}
 }
}
