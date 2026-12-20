#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <map>
#include <set>
#include <vector>
using U=__uint128_t;using I=uint64_t;
struct Hash{std::size_t operator()(U x)const{
 I a=I(x),b=I(x>>64);a^=(b+0x9e3779b97f4a7c15ULL+(a<<6)+(a>>2));
 a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);
}};
struct S{
 std::array<U,128>p{};std::vector<int>idx;int n=0;
 bool push(U x){
  for(int j:idx)if((x>>j)&1)x^=p[j];if(!x)return false;
  I hi=I(x>>64);int j=hi?127-__builtin_clzll(hi):63-__builtin_clzll(I(x));
  p[j]=x;idx.insert(std::lower_bound(idx.begin(),idx.end(),j,std::greater<int>()),j);++n;return true;
 }
 U red(U x)const{for(int j:idx)if((x>>j)&1)x^=p[j];return x;}
};
struct Gr{U first=0;std::vector<U>rest,ds;};
int main(int argc,char**argv){
 int d,e,f,a,b,n,w0=32;std::cin>>d>>e>>f>>a>>b>>n;
 if(argc>1)w0=std::stoi(argv[1]);
 int secs=(argc>2?std::stoi(argv[2]):90);
 auto start=std::chrono::steady_clock::now();
 auto timeup=[&]{return std::chrono::steady_clock::now()-start>std::chrono::seconds(secs);};
 std::vector<std::array<unsigned,3>>T(n);for(auto&v:T)std::cin>>v[0]>>v[1]>>v[2];
 auto ab=[&](unsigned x,unsigned y){U z=0;while(x){int i=__builtin_ctz(x);x^=(1u<<i);z|=U(y)<<(i*e);}return z;};
 auto print=[&](U x){std::cout<<I(x>>64)<<':'<<I(x);};
 S Y0;
 for(int k=0;k<f;++k){
  U x=0;for(auto u:T)if(u[2]>>k&1)x^=ab(u[0],u[1]);
  if(a>>k&1)x^=ab(b,w0);
  Y0.push(x);
 }
 assert((Y0.n==10||Y0.n==14)&&d*e<128);
 std::unordered_map<U,Gr,Hash>G;G.reserve(1u<<(d+e));
 for(unsigned x=1;x<(1u<<d);++x)for(unsigned y=1;y<(1u<<e);++y){
  U z=ab(x,y),q=Y0.red(z);auto &v=G[q];
  if(v.first)v.rest.push_back(z);else v.first=z;
 }
 S Z;const Gr &zero=G.at(0);Z.push(zero.first);for(U v:zero.rest)Z.push(v);
 int need=Y0.n-Z.n;assert(need>=4);
 std::vector<U>P;int maxd=0;
 for(auto&[q,v]:G)if(q&&!v.rest.empty()){
  S W;for(U x:v.rest)W.push(Z.red(x^v.first));
  if(W.n){P.push_back(q);maxd=std::max(maxd,W.n);for(int k:W.idx)v.ds.push_back(W.p[k]);}
 }
 std::sort(P.begin(),P.end());
 std::cout<<"grades "<<G.size()-1<<" zero "<<Z.n<<" productive "<<P.size()<<" largest "<<maxd<<" need "<<need<<"\n";
 assert(maxd+1<need);
 bool found=false,complete=true;std::vector<U>witness;
 std::set<std::vector<U>>visited;
 long tested=0,occ_reject=0,phase1=0,phase2=0;int maxg=0;
 auto plane=[&](U p,U q){
  std::vector<U>B{p,q,p^q};std::sort(B.begin(),B.end());return B;
 };
 auto widen=[&](std::vector<U>B,U c){
  if(std::binary_search(B.begin(),B.end(),c))return B;
  int n=B.size();B.push_back(c);for(int i=0;i<n;++i)B.push_back(B[i]^c);
  std::sort(B.begin(),B.end());return B;
 };
 auto test=[&](const std::vector<U>&F){
  if(found||!complete)return;
  if(timeup()){complete=false;return;}
  std::vector<std::pair<U,const Gr*>>J;
  S D1,GH;
  for(U q:F){
   auto t=G.find(q);if(t==G.end())continue;
   J.push_back({q,&t->second});GH.push(q);
   for(U x:t->second.ds)D1.push(x);
  }
  if(D1.n+static_cast<int>(J.size())-GH.n<need){++occ_reject;return;}
  if(!visited.insert(F).second)return;
  ++tested;
  // Direct lift span and grade dimension, not just counting potentially contributing vectors.
  S W=Z;
  for(auto [q,v]:J){W.push(v->first);for(U x:v->rest)W.push(x);}
  int gg=W.n-GH.n-Z.n;
  maxg=std::max(maxg,gg);
  if(gg>=need){found=true;witness=F;}
 };
 for(U q:P)test({q});
 std::set<std::vector<U>>BB;
 for(size_t i=0;i<P.size();++i)for(size_t j=i+1;j<P.size();++j)BB.insert(plane(P[i],P[j]));
 for(auto B:BB)test(B);
 std::cout.flush();
 // q and q+v are occupied exactly when two nonzero rank-one matrices sum
 // to an element of v+L. Enumerate only the 2^dim(L) low-rank slice candidates.
 std::vector<U> LY{0};for(int j:Y0.idx){
  int n=LY.size();for(int k=0;k<n;++k)LY.push_back(LY[k]^Y0.p[j]);
 }
 unsigned rowmask=(1u<<e)-1;
 std::map<U,std::vector<U>>cache;
 long edge_mat=0,edge_rank1=0,edge_rank2=0;
 auto edges=[&](U v)->const std::vector<U>&{
  auto f=cache.find(v);if(f!=cache.end())return f->second;
  std::vector<U>X;
  auto accept=[&](U x){
   U q=Y0.red(x),r=q^v;if(!q||!r)return;
   assert(G.contains(q)&&G.contains(r));X.push_back(std::min(q,r));
  };
  for(U y:LY){
   U z=y^v;++edge_mat;
   unsigned x=0,x1=0,u=0,u1=0;bool ok=true;
   for(int i=0;i<d&&z;++i,z>>=e){
    unsigned t=unsigned(z)&rowmask;
    if(!t)continue;
    if(!x)x=t;
    if(t==x){u|=1u<<i;continue;}
    if(!x1)x1=t;
    if(t==x1)u1|=1u<<i;
    else if(t==(x^x1)){u|=1u<<i;u1|=1u<<i;}
    else{ok=false;break;}
   }
   if(!ok||!x)continue;
   if(!x1){
    ++edge_rank1;
    for(unsigned t=1;t<(1u<<e);++t)if(t<(t^x))accept(ab(u,t));
    for(unsigned t=1;t<(1u<<d);++t)if(t<(t^u))accept(ab(t,x));
   }else{
    ++edge_rank2;
    accept(ab(u,x));accept(ab(u,x^x1));accept(ab(u^u1,x));
   }
  }
  std::sort(X.begin(),X.end());X.erase(std::unique(X.begin(),X.end()),X.end());
  return cache.emplace(v,std::move(X)).first->second;
 };
 for(auto B:BB){
  if(found||!complete)break;
  if(timeup()){complete=false;break;}
  S F0=Z,Q0;
  for(U q:B)if(G.contains(q)){
   Q0.push(q);const auto&v=G.at(q);F0.push(v.first);for(U x:v.rest)F0.push(x);
  }
  int base_gain=F0.n-Q0.n-Z.n;
  // With no new productive fibre, m occupied outside positions add at most m-1
  // internal directions, even if the old triangle had been dependent.
  int m0=need-base_gain+1;assert(m0>=2);
  std::set<U>E;
  auto visit=[&](U x){
   if(!x||std::binary_search(B.begin(),B.end(),x))return;
   U n=x;for(U q:B)n=std::min(n,x^q);
   if(E.insert(n).second)test(widen(B,x));
  };
  if(m0<=1){
   for(auto &[q,x]:G){visit(q);if(found||!complete)break;}
  }else{
   for(U q:P)visit(q);
   if(m0<=4)for(U q:B)for(U r:edges(q)){visit(r);if(found||!complete)break;}
  }
  phase1+=E.size();
 }
 if(!found&&complete)for(U q:P){
  int D0=G.at(q).ds.size(),m0=need-D0+3;
  if(m0>7)continue;
  auto&E=edges(q);
  if(m0>=6){
   // At least 5 external labels in 3 pairs: at least two full pairs.
   for(size_t i=0;i<E.size()&&!found&&complete;++i)
    for(size_t j=i+1;j<E.size()&&!found&&complete;++j){
     U u=E[i]^E[j];bool t=G.contains(u),s=G.contains(u^q);
     if((m0==7&&!(t&&s))||(m0==6&&!(t||s)))continue;
     auto F=widen(plane(q,E[i]),E[j]);
     int other=0;for(U v:F)if(v!=q&&G.contains(v)&&!G.at(v).ds.empty())++other;
     if(other)continue; // Already covered by the two-productive plane branch.
     ++phase2;test(F);
    }
  }else if(m0==5){
   // At least one full pair plus another external label.
   for(U x:E)for(auto &[y,r]:G)if(y){++phase2;test(widen(plane(q,x),y));if(found||!complete)break;}
  }else{
   complete=false; // not silently dropping 4-grade cases.
   break;
  }
  if(found||!complete)break;
 }
 long positive_lines=0,no_productive_ex=0;
 if(!found&&complete&&need==4){
  assert(3==13-Y0.n||3==17-Y0.n);
  std::set<std::vector<U>> PL;
  auto emit=[&](U x,U y,U z,bool trans){
   auto tr=[&](U w){
    U r=0;for(int i=0;i<e;++i)for(int j=0;j<d;++j)
     if((w>>(i*d+j))&1)r|=U(1)<<(j*e+i);
    return r;
   };
   if(trans){x=tr(x);y=tr(y);z=tr(z);}
   U a=Y0.red(x),b=Y0.red(y),c=Y0.red(z);assert((a^b^c)==0);
   if(a&&b&&c&&!G.at(a).ds.size()&&!G.at(b).ds.size()&&!G.at(c).ds.size())
    PL.insert(plane(a,b));
  };
  auto fact3=[&](U X,int D,int E,bool trans,int only){
   unsigned MASK=(1u<<E)-1;std::vector<unsigned>R(D),basis,sp{0};
   for(int i=0;i<D;++i){
    R[i]=unsigned(X>>(i*E))&MASK;
    if(std::find(sp.begin(),sp.end(),R[i])==sp.end()){
     basis.push_back(R[i]);int n=sp.size();for(int j=0;j<n;++j)sp.push_back(sp[j]^R[i]);
     if(basis.size()>3)return;
    }
   }
   int q=basis.size();if(q<2||only&&q!=only)return;
   auto bar=[&](unsigned u,unsigned v){
    U z=0;while(u){int i=__builtin_ctz(u);u^=1u<<i;z|=U(v)<<(i*E);}return z;
   };
   if(q==3){
    for(int u=1;u<8;++u)for(int v=u+1;v<8;++v)for(int w=v+1;w<8;++w){
     if((u^v)==w)continue;
     std::array<unsigned,3>V{sp[u],sp[v],sp[w]},P{};
     for(int i=0;i<D;++i){
      int t=0;for(;t<8;++t){
       unsigned x=0;for(int j=0;j<3;++j)if(t>>j&1)x^=V[j];
       if(x==R[i])break;
      }
      assert(t<8);for(int j=0;j<3;++j)if(t>>j&1)P[j]|=1u<<i;
     }
     emit(bar(P[0],V[0]),bar(P[1],V[1]),bar(P[2],V[2]),trans);
    }
   }else{
    for(int u=1;u<4;++u)for(int v=u;v<4;++v)for(int w=v;w<4;++w){
     if(u==w)continue;
     std::array<unsigned,3>V{sp[u],sp[v],sp[w]},P{};
     unsigned K=0;
     for(int t=1;t<8;++t){
      unsigned x=0;for(int j=0;j<3;++j)if(t>>j&1)x^=V[j];
      if(!x){K=t;break;}
     }
     assert(K);
     for(int i=0;i<D;++i){
      int t=0;for(;t<8;++t){
       unsigned x=0;for(int j=0;j<3;++j)if(t>>j&1)x^=V[j];
       if(x==R[i])break;
      }
      assert(t<8);for(int j=0;j<3;++j)if(t>>j&1)P[j]|=1u<<i;
     }
     for(unsigned x=0;x<(1u<<D);++x){
      std::array<unsigned,3>U0=P;for(int j=0;j<3;++j)if(K>>j&1)U0[j]^=x;
      if(U0[0]&&U0[1]&&U0[2])
       emit(bar(U0[0],V[0]),bar(U0[1],V[1]),bar(U0[2],V[2]),trans);
     }
    }
   }
  };
  for(U x:LY)if(Z.red(x)){
   if(timeup()){complete=false;break;}
   fact3(x,d,e,false,0);
   U t=0;for(int i=0;i<d;++i)for(int j=0;j<e;++j)if((x>>(i*e+j))&1)t|=U(1)<<(j*d+i);
   fact3(t,e,d,true,2); // rank-three already covered, rank-two may have column rank two instead.
  }
  positive_lines=PL.size();
  for(auto B:PL){
   if(timeup()){complete=false;break;}
   if(found||!complete)break;
   const auto E=edges(B[0]);
   for(U q:E){
    if(std::binary_search(B.begin(),B.end(),q))continue;
    std::array<U,4>C{q,q^B[0],q^B[1],q^B[2]};
    bool ok=true;
    for(U v:C)if(!G.contains(v)||!G.at(v).ds.empty()){ok=false;break;}
    if(ok){++no_productive_ex;test(widen(B,q));}
    if(found||!complete)break;
   }
  }
 }
 std::cout<<"FINAL "<<(found?"found":complete?"no":"unknown")<<" shift "<<w0<<" planes "<<BB.size()<<" occupancy_test "<<tested
  <<" occupancy_reject "<<occ_reject<<" phase_general "<<phase1<<" phase_single "<<phase2<<" edge_slice_checks "<<edge_mat<<" ranks1_2 "<<edge_rank1<<" "<<edge_rank2<<" positive_zero_prod_lines "<<positive_lines<<" no_prod_extensions "<<no_productive_ex<<" max "<<maxg<<"\n";
 if(found){
  S W;std::vector<U>C;
  auto add=[&](U x){if(W.push(x))C.push_back(x);};
  add(zero.first);for(auto x:zero.rest)add(x);
  for(U q:witness)if(G.contains(q)){auto&v=G.at(q);add(v.first);for(U x:v.rest)add(x);}
  assert(W.n<=Y0.n+3);for(int j:Y0.idx)assert(!W.red(Y0.p[j]));
  std::cout<<"basis";
  for(U x:C){std::cout<<' ';print(x);}std::cout<<"\n";
 }
}
