#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=unsigned;
using Q=uint64_t;
using X=__uint128_t;
U low(X x){assert(x);return Q(x)?std::countr_zero(Q(x)):64+std::countr_zero(Q(x>>64));}
struct Lin{
 std::array<X,128> f{};U r=0;
 bool add(X x){
  while(x){int i=low(x);if(!f[i]){f[i]=x;r++;return true;}x^=f[i];}
  return false;
 }
};
Q m2(U x,U y,U d){Q s=0;for(;x;x&=x-1)s|=Q(y)<<(d*std::countr_zero(x));return s;}
X m3(U x,U y,U z,U db,U dc){X s=0;for(U u=x;u;u&=u-1)for(U v=y;v;v&=v-1)s|=X(z)<<(dc*(db*std::countr_zero(u)+std::countr_zero(v)));return s;}
constexpr U N=13;
bool linked(const std::array<U,N>&T,U d){
 std::array<U,8>P{},Q{};U r=0;
 for(U x:T){
  U h=0;
  while(x){U j=std::countr_zero(x);if(!P[j]){P[j]=x;Q[j]=h^(1u<<r++);break;}x^=P[j];h^=Q[j];}
 }
 if(r!=d)return false;
 std::array<U,8>K{};
 for(U x:T){
  U h=0;while(x){U j=std::countr_zero(x);x^=P[j];h^=Q[j];}
  for(U y=h;y;y&=y-1)K[std::countr_zero(y)]|=h;
 }
 U seen=1,old=0;
 while(seen!=old){old=seen;for(U x=old;x;x&=x-1)seen|=K[std::countr_zero(x)];}
 return seen==(1u<<d)-1;
}
struct Trial {
 const U da,db,dc,want;
 std::array<U,N> A{},B{},C{},ra{};
 std::array<std::array<U,N>,N> pi{};std::array<U,N> tail{};
 std::array<std::array<Q,64>,32> ab{},ac{},bc{};
 std::array<std::array<std::array<X,64>,32>,16> abc{};
 std::vector<std::array<U,16>> G;
 std::array<Q,8> n{};Q sample=0;
 std::array<U,32> mu{};
 std::array<std::array<U,5>,N> ta{},tb{};
 U qdim=0;
 bool audit=false;
 bool dump=false;
 Trial(U a,U b,U c,U r,bool p,bool q): da(a),db(b),dc(c),want(r),audit(q),dump(p){
  A.fill(0);C.fill(0);
  for(U x=1;x<(1u<<da);x++)for(U y=1;y<(1u<<db);y++){
   ab[x][y]=m2(x,y,db);
   for(U z=1;z<(1u<<dc);z++)abc[x][y][z]=m3(x,y,z,db,dc);
  }
  for(U x=1;x<(1u<<da);x++)for(U z=1;z<(1u<<dc);z++)ac[x][z]=m2(x,z,dc);
  for(U y=1;y<(1u<<db);y++)for(U z=1;z<(1u<<dc);z++)bc[y][z]=m2(y,z,dc);
  std::array<U,16>T{};
  auto group=[&](auto &self,U d)->void{
   if(d==da){G.push_back(T);return;}
   U t=1u<<d,mask=0;for(U i=0;i<t;i++)mask|=1u<<T[i];
   for(U x=1;x<(1u<<da);x++)if(!(mask>>x&1)){
    for(U i=0;i<t;i++)T[t+i]=x^T[i];
    self(self,d+1);
   }
  };
  group(group,0); assert(G.size()==(da==3?168:20160));
 }
 void evaluate(const std::array<U,6>&K){
  for(U i=0;i<N;i++){
   C[i]=0;for(U j=0;j<dc;j++)C[i]|=((K[j]>>i)&1)<<j;
   if(!C[i])return;
  }
  for(U i=0;i<N;i++){
   U key1=ac[A[i]][C[i]],key2=bc[B[i]][C[i]];
   // Exactly one atom per paired factor in a minimal detected tape.
   for(U j=0;j<i;j++)if(ac[A[j]][C[j]]==key1||bc[B[j]][C[j]]==key2)return;
  }
  n[3]++;
  Lin L;
  for(U i=0;i<N;i++){L.add(ac[A[i]][C[i]]);if(L.r>N-db)return;}
  if(L.r<da+dc-1)return;
  n[4]++;L=Lin{};
  for(U i=0;i<N;i++){L.add(bc[B[i]][C[i]]);if(L.r>N-da)return;}
  if(L.r<db+dc-1)return;
  n[5]++;L=Lin{};
  X carry=0,odd=0;
  for(U i=0;i<N;i++){
   X q=abc[A[i]][B[i]][C[i]];L.add(q);carry^=odd&q;odd^=q;
  }
  assert(!odd);if(L.r!=N-1)return;
  n[6]++;
  if(audit&&(n[6]&1023)==1){
   auto direct=[&](U x,U y,U z){
    X q=0;
    for(U i=0;i<da;i++) if(x>>i&1)
    for(U j=0;j<db;j++) if(y>>j&1)
    for(U k=0;k<dc;k++) if(z>>k&1)
      q|=X(1)<<((k*db+j)*da+i);
    return q;
   };
   U cnt[128]{};
   for(U j=0;j<N;j++)
    for(X v=direct(A[j],B[j],C[j]);v;v&=v-1)cnt[low(v)]++;
   X actual=0;
   for(U j=0;j<da*db*dc;j++){assert(!(cnt[j]%2));actual|=X((cnt[j]/2)%2)<<j;}
   std::array<X,128> E{};
   auto reduce=[&](X x,bool store){
    while(x){U p=x>>64?127-std::countl_zero(Q(x>>64)):63-std::countl_zero(Q(x));if(!E[p]){if(store)E[p]=x;return x;}x^=E[p];}
    return X(0);
   };
   for(U j=0;j<N;j++){
    U a=A[j],b=B[j],c=C[j];
    for(U k=0;k<da;k++)reduce(direct(1u<<k,b,c),true);
    for(U k=0;k<db;k++)reduce(direct(a,1u<<k,c),true);
    for(U k=0;k<dc;k++)reduce(direct(a,b,1u<<k),true);
   }
   assert(!reduce(actual,false));sample++;
  }
  if(dump){std::cout<<"circuit";for(U i=0;i<N;i++)std::cout<<' '<<(A[i]|B[i]<<4|C[i]<<9);std::cout<<'\n';}
  // Quotient the Jacobian/carry by span(AB) ⊗ C (the entire C-leg variation space).
  X cc=0;
  for(U j=0;j<da*db;j++){
   U h=(carry>>(dc*j))&((1u<<dc)-1);
   if(h)cc^=m2(mu[j],h,dc);
  }
  if(!cc)return;
  L=Lin{};
  for(U j=0;j<N;j++){
   U z=C[j];
   for(U k=0;k<da;k++)L.add(m2(ta[j][k],z,dc));
   for(U k=0;k<db;k++)L.add(m2(tb[j][k],z,dc));
   if(L.r==qdim*dc)return;
  }
  if(!L.add(cc))return;
  n[7]++;
  std::cout<<"witness";
  for(U i=0;i<N;i++)std::cout<<" ("<<A[i]<<","<<B[i]<<","<<C[i]<<")";
  std::cout<<"\n";
 }
 void leaf(){
  n[1]++;
  if(!linked(B,db))return;
  U d=0,t=0;std::array<U,6>K{};
  std::array<Q,32> R{};std::array<U,32>P{};
  for(U i=0;i<N;i++){
   Q x=ab[A[i]][B[i]];U w=1u<<i;
   while(x){U p=std::countr_zero(x);if(!R[p]){R[p]=x;P[p]=w;break;}x^=R[p];w^=P[p];}
   if(!x){assert(d<K.size());K[d++]=w;t|=w;}
  }
  assert(d==N-want);if(t!=(1u<<N)-1)return;
  U free=0;for(U j=0;j<da*db;j++)if(!R[j])free|=1u<<j;
  qdim=std::popcount(free);assert(qdim==da*db-want&&qdim*dc<=64);
  auto reduce=[&](U x){
   for(U j=0;j<da*db;j++)if((x>>j&1)&&R[j])x^=R[j];
   U w=0;for(U p=free,j=0;p;p&=p-1,j++)w|=((x>>std::countr_zero(p))&1)<<j;
   return w;
  };
  for(U j=0;j<da*db;j++)mu[j]=reduce(1u<<j);
  for(U i=0;i<N;i++){
   for(U j=0;j<da;j++)ta[i][j]=reduce(ab[1u<<j][B[i]]);
   for(U j=0;j<db;j++)tb[i][j]=reduce(ab[A[i]][1u<<j]);
  }
  n[2]++;
  if(d==dc){evaluate(K);return;}
  assert(d==dc+1);
  for(U f=1;f<(1u<<d);f++){
   U j=std::countr_zero(f);std::array<U,6> H{};
   for(U i=0,p=0;i<d;i++)if(i!=j)H[p++]=K[i]^((f>>i&1)?K[j]:0);
   evaluate(H);
  }
 }
 void dfs(U i,U d,std::array<U,32> R,U r){
  n[0]++;
  if(i==N){if(d==db&&r==want)leaf();return;}
  if(d+N-i<db||r+N-i<want)return;
  if(i && tail[i]>tail[i-1]){
   U cov=0;std::array<U,32>P{},W{};
   for(U j=0;j<i;j++){
    U z=m2(pi[i][j],B[j],db),t=1u<<j;
    while(z){U q=std::countr_zero(z);if(!P[q]){P[q]=z;W[q]=t;break;}z^=P[q];t^=W[q];}
    if(!z)cov|=t;
   }
   if(cov!=(1u<<i)-1)return;
  }
  U lo=(i&&A[i]==A[i-1])?B[i-1]+1:1;
  U hi=std::min<U>((1u<<d),(1u<<db)-1);
  for(U b=lo;b<=hi;b++){
   U nb=d+(b>>d),rr=r;Q q=ab[A[i]][b];auto F=R;
   while(q){U p=std::countr_zero(q);if(!F[p]){F[p]=q;rr++;break;}q^=F[p];}
   if(rr>want||rr>nb+want-db||rr>ra[i]+want-da)continue;
   B[i]=b;dfs(i+1,nb,F,rr);
  }
 }
 void run(U select,U start){
  U cutoff=(1u<<da),upper=1u<<(cutoff-1);
  std::vector<char> seen(upper);U rep=0,rawSupp=0,weightedSupp=0;
  auto apply=[&](U x,const std::array<U,16>&T){
   U r=0;for(;x;x&=x-1)r|=1u<<(T[std::countr_zero(x)+1]-1);return r;
  };
  std::array<U,16> T0{},T1{};
  for(U u=1;u<cutoff;u++){
   T0[u]=((u<<1)&(cutoff-1))|(u>>(da-1));
   T1[u]=u^((u&1)?2:0);
  }
  for(U s=1;s<upper;s++){
   if(seen[s]||std::popcount(s)>N)continue;
   std::vector<U> queue{s};seen[s]=1;
   for(U i=0;i<queue.size();i++)for(const auto &T:{T0,T1}){
    U u=apply(queue[i],T);
    if(!seen[u]){seen[u]=1;queue.push_back(u);}
   }
   std::vector<U> support;Lin L;
   for(U p=s;p;p&=p-1){U x=std::countr_zero(p)+1;L.add(x);support.push_back(x);}
   if(L.r!=da)continue;
   rawSupp++;
   std::vector<const std::array<U,16>*> Gs;
   
   for(const auto &g:G) if(apply(s,g)==s)Gs.push_back(&g);
   assert(Gs.size()*queue.size()==G.size()); // independent stabilizer size cross-check.
   std::array<U,16> W{};
   auto part=[&](auto &self,U j,U rem)->void{
    if(j==support.size()){
     if(rem)return;
     for(const auto *t:Gs){
      bool min=true;
      for(U x:support)if(W[x]!=W[(*t)[x]]){min=W[x]>W[(*t)[x]];break;}
      if(!min)return;
     }
     rep++;weightedSupp+=queue.size();
     if((select&&rep!=select)||rep<start)return;
     U k=0;Lin h;for(U x:support)for(U p=0;p<W[x];p++){A[k]=x;h.add(x);ra[k++]=h.r;}
     assert(k==N&&h.r==da);
     if(!linked(A,da))return;
     for(U i=0;i<N;i++){
      std::array<U,8>M{};U r=0;Lin F;
      for(U x=1;x<(1u<<da);x++){
       bool ok=true;for(U j=i;j<N;j++)ok&=!(std::popcount(A[j]&x)&1);
       if(ok&&F.add(x))M[r++]=x;
      }
      tail[i]=r;
      for(U j=0;j<i;j++){
       pi[i][j]=0;
       for(U t=0;t<r;t++) pi[i][j]|=(std::popcount(A[j]&M[t])&1)<<t;
      }
     }
     Q n0=n[0];dfs(0,0,{},0);
     std::cerr<<da<<db<<dc<<' '<<want<<" profile="<<rep<<" nodes="<<n[0]-n0<<" total="<<n[0]<<" circuits="<<n[6]<<" obstruction="<<n[7]<<'\n';
     return;
    }
    for(U w=1;w+support.size()-j-1<=rem;w++){W[support[j]]=w;self(self,j+1,rem-w);}
   };
   part(part,0,N);
  }
  std::cout<<"summary "<<da<<db<<dc<<' '<<want<<" start="<<start<<" support_orbits="<<rawSupp<<" A_orbits="<<rep;
  for(U j=0;j<n.size();j++)std::cout<<" n"<<j<<"="<<n[j];
  if(audit)std::cout<<" direct_samples="<<sample;
  std::cout<<'\n';
 }
};
int main(int argc,char **argv){
 assert(argc>=5);
 Trial T(std::stoul(argv[1]),std::stoul(argv[2]),std::stoul(argv[3]),std::stoul(argv[4]),argc>5&&std::string(argv[5])=="dump",argc>5&&std::string(argv[5])=="audit");
 T.run(argc>5&&!T.dump&&!T.audit?std::stoul(argv[5]):0,argc>6?std::stoul(argv[6]):1);
}
