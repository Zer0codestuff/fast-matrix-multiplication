#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;
using Ranks=std::array<unsigned,7>;
struct Lin{
 std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
 std::vector<unsigned> kernel() const{
  std::vector<unsigned> a;
  for(unsigned j=0;j<16;j++)if(!A[j]){
   unsigned x=1<<j;
   for(unsigned k=0;k<16;k++)if(__builtin_popcount(A[k]&x)&1)x^=1<<k;
   for(unsigned k=0;k<16;k++)assert(!(__builtin_popcount(A[k]&x)&1));
   a.push_back(x);
  }
  return a;
 }
};
U dy(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
U mul(U a,U b){
 U z=0;
 for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)if(a>>(4*i+j)&1)z^=((b>>(4*j))&15)<<(4*i);
 return z;
}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=2)return 1;
 const unsigned req=std::stoul(argv[1]);assert(req==2||req==3);
 Lin W0;std::array<U,7>B;
 for(unsigned e=0;e<7;e++){unsigned a,b,c;std::cin>>a>>b>>c;B[e]=dy(a,b);assert(W0.add(B[e],1<<e));}
 static std::array<U,65536> outside{};
 static std::array<uint8_t,65536> inner{},rk{};
 static std::array<std::array<unsigned,9>,65536> eq{};
 std::vector<unsigned> free;for(unsigned j=0;j<16;j++)if(!W0.A[j])free.push_back(j);assert(free.size()==9);
 for(unsigned u=0;u<65536;u++){
  auto [z,c]=W0.get(u);
  for(unsigned j=0;j<9;j++)outside[u]|=((z>>free[j])&1)<<j;
  inner[u]=c;
  Lin L;for(unsigned j=0;j<4;j++)L.add((u>>(4*j))&15);rk[u]=L.r;
 }
 for(unsigned r=0;r<65536;r++)for(unsigned i=0;i<16;i++){
  unsigned z=outside[mul(1<<i,r)];
  for(unsigned j=z;j;j&=j-1)eq[r][__builtin_ctz(j)]|=1u<<i;
 }
 std::set<Ranks> unique;
 const std::array<std::array<unsigned,3>,3>L{{{0,1,5},{0,2,3},{0,4,6}}};
 std::array<std::set<unsigned>,3> line;
 auto addP=[&](std::array<std::array<Lin,7>,3>& LR){
  for(unsigned m=0;m<3;m++){
   unsigned p=0;for(int u=6;u>=0;u--){assert(LR[m][u].r<=4);p=p*5+LR[m][u].r;}
   line[m].insert(p);
  }
 };
 W visited=0,feasible=0,strict=0,skipped=0;
 unsigned roots=0;
 std::vector<unsigned> I;
 auto root=[&](){
  U A=0;for(unsigned i=0;i<I.size();i++)A|=dy(I[i],1<<i);
  assert(rk[A]==req);roots++;
  Lin n;
  for(unsigned j=0;j<9;j++){
   unsigned x=0;for(unsigned i=0;i<16;i++)x|=((outside[mul(A,1<<i)]>>j)&1)<<i;n.add(x);
  }
  auto R0=n.kernel();
  const unsigned dim=R0.size();
  std::vector<U> actual(1u<<dim);
  for(unsigned y=1;y<actual.size();y++)actual[y]=actual[y&(y-1)]^R0[__builtin_ctz(y)];
  std::vector<std::vector<unsigned>> pool(dim);
  for(unsigned y=1;y<actual.size();y++)if(rk[actual[y]]<=req)pool[31-__builtin_clz(y)].push_back(y);
  std::vector<unsigned> J,all{0};
  std::array<W,5> tested{},ok{},active{};
  auto rec=[&](auto &self,unsigned d,unsigned cap,unsigned forbidden,Lin C,const Lin& F)->void{
   if(d){
    tested[d]++;
    if(F.r==4){
     ok[d]++;auto K=C.kernel();bool skip=false;
     std::vector<U> X(1u<<K.size());
     for(unsigned y=1;y<X.size();y++){
      X[y]=X[y&(y-1)]^K[__builtin_ctz(y)];
      if(rk[X[y]]>req){skip=true;break;}
     }
     if(!skip){
      active[d]++;
      std::array<Lin,7> ranks;std::array<std::array<Lin,7>,3> LR;
      for(unsigned u:K){
       std::array<unsigned,7>X{};
       for(unsigned k=0;k<J.size();k++){
        const auto M=mul(u,actual[J[k]]);assert(!outside[M]);
        for(unsigned q=inner[M];q;q&=q-1)X[__builtin_ctz(q)]|=1<<k;
       }
       for(unsigned e=0;e<7;e++)ranks[e].add(X[e]);
       for(unsigned m=0;m<3;m++)for(unsigned u=1;u<8;u++){
        unsigned r=0;for(unsigned i=0;i<3;i++)if(u>>i&1)r^=X[L[m][i]];
        LR[m][u-1].add(r);
       }
      }
      Ranks P{};for(unsigned e=0;e<7;e++)P[e]=ranks[e].r;unique.insert(P);addP(LR);
     }
    }
   }
   if(d==4)return;
   for(unsigned p=0;p<cap;p++)if(!(forbidden>>p&1))for(unsigned y:pool[p]){
    bool yes=true;for(unsigned z:all)if(rk[actual[y^z]]>req){yes=false;break;}if(!yes)continue;
    auto G=F;auto D=C;unsigned v=actual[y];
    for(unsigned j=0;j<4;j++){
     unsigned u=0;for(unsigned i=0;i<4;i++)u|=((v>>(4*i+j))&1)<<i;G.add(u);
    }
    for(unsigned x:eq[v])if(x)D.add(x);
    J.push_back(y);const unsigned t=all.size();
    for(unsigned i=0;i<t;i++)all.push_back(all[i]^y);
    self(self,d+1,p,forbidden|y,D,G);
    all.resize(t);J.pop_back();
   }
  };
  rec(rec,0,dim,0,Lin{},Lin{});
  std::cerr<<"r "<<req<<" root "<<A<<" dim "<<dim<<" tested";
  for(unsigned d=1;d<=4;d++){std::cerr<<' '<<tested[d];visited+=tested[d];}
  std::cerr<<" full-column";
  for(unsigned d=1;d<=4;d++){std::cerr<<' '<<ok[d];feasible+=ok[d];}
  std::cerr<<" residual";
  for(unsigned d=1;d<=4;d++){std::cerr<<' '<<active[d];strict+=active[d];skipped+=ok[d]-active[d];}
  std::cerr<<'\n';
 };
 for(unsigned m=1;m<16;m++)if(__builtin_popcount(m)==req){
  std::vector<unsigned>P;for(unsigned u=m;u;u&=u-1)P.push_back(__builtin_ctz(u));
  auto dfs=[&](auto &self,unsigned j)->void{
   if(j==req){root();return;}
   const unsigned p=P[j],mask=((1u<<p)-1)&~m;
   for(unsigned u=mask;;u=(u-1)&mask){I.push_back(u|(1u<<p));self(self,j+1);I.pop_back();if(!u)break;}
  };dfs(dfs,0);
 }
 assert(roots==(req==3?15:35));
 unsigned n=0;
 for(const auto &p:unique){
  bool maximal=true;
  for(const auto &q:unique)if(p!=q){
   bool yes=true;for(unsigned j=0;j<7;j++)yes&=p[j]<=q[j];if(yes){maximal=false;break;}
  }
  if(maximal){n++;std::cout<<"profile";for(auto a:p)std::cout<<' '<<a;std::cout<<'\n';}
 }
 std::cerr<<"roots "<<roots<<" visited "<<visited<<" full-column "<<feasible<<" residual "<<strict<<" skipped "<<skipped
          <<" unique "<<unique.size()<<" maximal "<<n<<'\n';
 for(unsigned m=0;m<3;m++)for(unsigned a:line[m])std::cout<<"line "<<m<<' '<<a<<'\n';
}
