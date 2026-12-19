#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <chrono>
#include <random>
using U=uint32_t;using V=uint64_t;
struct C{U p,m;};
unsigned pc(U u){return __builtin_popcount(u);}
int dot(C x,C y){int h=pc(x.p&y.p)+pc(x.m&y.m)-pc(x.p&y.m)-pc(x.m&y.p);return (h%3+3)%3;}
void step(V&p,V&n,V a,V b){
 V x=(p&~(a|b))|(a&~(p|n))|(n&b), y=(n&~(a|b))|(b&~(p|n))|(p&a);p=x;n=y;
}
struct L{
 std::array<V,16>P{},N{};
 void plus(C w,U delta){
  U k=delta>>6,d=delta&63;
  step(P[k],N[k],V(w.p)<<d,V(w.m)<<d);
  if(d&&d+32>64){step(P[k+1],N[k+1],V(w.p)>>(64-d),V(w.m)>>(64-d));}
 }
 int hi(U last)const{for(int j=last;j>=0;j--){V z=P[j]|N[j];if(z)return 64*j+63-__builtin_clzll(z);}return -1;}
 void red(L const&b,U h){
  U k=h>>6;bool neg=(P[k]>> (h&63))&1;
  for(U i=0;i<=k;i++)if(neg)step(P[i],N[i],b.N[i],b.P[i]);else step(P[i],N[i],b.P[i],b.N[i]);
 }
 void norm(U h){if((N[h>>6]>>(h&63))&1)std::swap(P,N);}
};
struct Spec{
 U c,p;std::vector<U>X,Y;std::array<int,128>J;
 Spec(U a,U b):c(a),p(b){J.fill(-1);for(U q=0;q<(1u<<c);q++){if(pc(q)==p)X.push_back(q);if(pc(q)==p+1){J[q]=Y.size();Y.push_back(q);}}}
};
struct Case{U cs;std::array<U,3>D;std::vector<std::array<C,3>>T;};
unsigned binom(U n,U k){U a=1;for(U i=0;i<k;i++)a=a*(n-i)/(i+1);return a;}
unsigned rank(Case const&X,U j,Spec const&S,std::vector<C>const&H){
 U a=0,b=2; if(j==0)a=1;if(j==2)b=1;
 U da=X.D[a],db=X.D[b],nr=da*S.X.size(),nc=db*S.Y.size();assert(nr<=960&&nc<=960);
 std::vector<L>F(nr);
 for(auto T:X.T){
  U Q=0,P=0,N=0;for(U i=0;i<H.size();i++){U v=dot(T[j],H[i]);if(v){Q|=1u<<i;if(v==2)N|=1u<<i;}}
  U U0=T[a].p|T[a].m;
  for(U r=0;r<S.X.size();r++){
   U w=S.X[r];
   for(U s=Q&~w;s;s&=s-1){
    U g=s&-s,t=S.J[w|g];bool beta=(pc(w&(g-1))^pc(N&g))&1;
    for(U u=U0;u;u&=u-1){
     U l=__builtin_ctz(u);
     C h=T[b];if(beta^bool((T[a].m>>l)&1))std::swap(h.p,h.m);
     F[r*da+l].plus(h,db*t);
    }
   }
  }
 }
 std::vector<L>B(nc);std::vector<uint8_t>H0(nc,0);U r=0;
 for(auto v:F)for(int j=v.hi((nc-1)>>6);j>=0;j=v.hi(j>>6)){
  if(H0[j])v.red(B[j],j);else{v.norm(j);B[j]=v;H0[j]=1;r++;break;}
 }
 return r;
}
int main(int argc,char**argv){
 U seconds=argc>1?atoi(argv[1]):55, per=argc>2?atoi(argv[2]):55;
 auto t0=std::chrono::steady_clock::now();auto done=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()>=seconds;};
 std::mt19937 rr(672);U n;std::cin>>n;
 std::array<std::array<U,2>,8>Tests{{{4,1},{4,2},{5,2},{6,2},{6,3},{7,3},{3,1},{5,1}}};
 for(U i=0;i<n;i++){
  Case X;U m;std::cin>>X.cs>>X.D[0]>>X.D[1]>>X.D[2]>>m;X.T.resize(m);
  for(auto&t:X.T)for(auto&u:t){std::cin>>u.p>>u.m;assert(!(u.p&u.m));}
  U count=0,xslack=~0u;bool good=false;
  for(auto cp:Tests){
   if(good||done())break;Spec S(cp[0],cp[1]);U scale=binom(cp[0]-1,cp[1]),goal=31*scale;
   for(U a=0;a<3;a++){
    U di=a==0?1:0,dj=a==2?1:2;
    if(S.X.size()*X.D[di]<goal||S.Y.size()*X.D[dj]<goal)continue;
    std::vector<C>B,H(S.c);U sr=0,local=0;
    for(U step=0;step<per;step++){
     if(!(++count&31)&&done())break;
     U k=rr()%13;auto J=H;
     if(!step||!k){
      for(C&c:J){c={0,0};for(U b=0;b<X.D[a];b++){U x=rr()%3;if(x==1)c.p|=1u<<b;else if(x==2)c.m|=1u<<b;}}
     }else if(k==1&&!B.empty())J=B;
     else{
      U i=rr()%J.size(),j=rr()%X.D[a],w=rr()%3;J[i].p&=~(1u<<j);J[i].m&=~(1u<<j);
      if(w==1)J[i].p|=1u<<j;else if(w==2)J[i].m|=1u<<j;
     }
     U z=rank(X,a,S,J);assert(z<=m*scale);
     if(z>=local||k<2){local=z;H=J;}
     if(z>sr){sr=z;B=J;}
     if(z>goal){good=true;break;}
    }
    if(!B.empty()&&(good||goal-sr<=xslack)){
     xslack=good?0:goal-sr;
     std::cout<<"BEST "<<X.cs<<" "<<a<<" "<<S.c<<" "<<S.p<<" "<<sr<<" "<<int(goal)-int(sr);
     for(auto C:B)std::cout<<" "<<C.p<<" "<<C.m;std::cout<<"\n"<<std::flush;
    }
    if(good)break;
   }
  }
  std::cout<<"CASE "<<X.cs<<" "<<count<<" "<<good<<"\n"<<std::flush;
  if(done())break;
 }
}
