// Rank-four corrective matrices in W* having a rank-four outer contraction on both sides.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct Lin{std::array<unsigned,16>P{};unsigned r=0;bool add(unsigned x){while(x){const unsigned j=31-__builtin_clz(x);if(!P[j]){P[j]=x;++r;return true;}x^=P[j];}return false;}};
unsigned mat(unsigned a,unsigned b){unsigned x=0;for(unsigned i=0;i<4;i++)if(a>>i&1)x|=b<<(4*i);return x;}
unsigned tr(unsigned U){unsigned x=0;for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)if(U>>(4*i+j)&1)x|=1<<(4*j+i);return x;}
unsigned col(unsigned U,unsigned i){return (U>>(4*i))&15;}
unsigned prod(unsigned A,unsigned B){unsigned x=0;for(unsigned i=0;i<4;i++)x^=mat(col(A,i),col(B,i));return x;}
unsigned rank(unsigned A){Lin P;for(unsigned j=0;j<4;j++)P.add(col(A,j));return P.r;}
std::array<int,65536> nat;
std::vector<unsigned> W0;
std::vector<std::array<unsigned,3>> Lines;
W visited[5]{},hard[5]{},profiles[5][8]{};
std::map<std::vector<unsigned>,W> distinct;
std::vector<unsigned> span(const std::vector<unsigned>&P){
 std::vector<unsigned>S{0};for(unsigned p:P){auto A=S;for(unsigned x:A)S.push_back(x^p);}return S;
}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 std::array<unsigned,7>P,C;
 for(unsigned j=0;j<7;j++){unsigned a,b,c;std::cin>>a>>b>>c;P[j]=mat(a,b);C[j]=c;}
 for(unsigned i=0;i<7;i++)for(unsigned j=i+1;j<7;j++)for(unsigned k=j+1;k<7;k++)if((C[i]^C[j]^C[k])==0)Lines.push_back({i,j,k});
 if(Lines.size()!=3)return 5;
 nat.fill(-1);for(unsigned n=0;n<128;n++){unsigned x=0;for(unsigned i=0;i<7;i++)if(n>>i&1)x^=P[i];if(nat[x]>=0)return 9;nat[x]=n;W0.push_back(x);}
 constexpr unsigned Ident=33825;
 std::vector<U> right;
 for(unsigned x:W0)right.push_back(x);
 unsigned roots=0;
 for(unsigned V:right){
  if(rank(V)!=4)continue;
  std::vector<unsigned>B{Ident};Lin base;base.add(Ident);
  for(unsigned U=0;U<65536;U++)if(nat[prod(U,V)]>=0&&base.add(U))B.push_back(U);
  if(B.size()!=7)return 6;
  ++roots;
  auto full=span(B);
  std::array<std::array<int,128>,128> X;
  for(unsigned a=0;a<128;a++)for(unsigned b=0;b<128;b++)X[a][b]=nat[prod(full[a],right[b])];
  std::vector<unsigned> pivot;
  auto branch=[&](auto &self,unsigned d,unsigned from)->void{
   if(d){
    for(unsigned i=from;i+d<=7;i++){pivot.push_back(i);self(self,d-1,i+1);pivot.pop_back();}
    return;
   }
   std::vector<unsigned>K{1};
   auto eval=[&](auto&self,unsigned i)->void{
    if(i<pivot.size()){
     unsigned b=(1<<pivot[i])-1;b&=~1;
     for(auto q:pivot)b&=~(1<<q);
     for(unsigned a=b;;a=(a-1)&b){K.push_back((1<<pivot[i])|a);self(self,i+1);K.pop_back();if(!a)break;}
     return;
    }
    const unsigned s=K.size();++visited[s];
    Lin H;std::vector<unsigned> Z;
    for(unsigned z=1;z<128;z++){
     bool ok=true;for(unsigned u:K)if(X[u][z]<0){ok=false;break;}
     if(ok&&H.add(right[z]))Z.push_back(z);
    }
    if(!H.r)std::abort();
    std::array<Lin,7> rankP;
    for(unsigned z:Z)for(unsigned e=0;e<7;e++){
     unsigned c=0;for(unsigned i=0;i<K.size();i++)c|=(X[K[i]][z]>>e&1)<<i;
     rankP[e].add(c);
    }
    bool yes=false;
    for(auto T:Lines)if(rankP[T[0]].r>=2&&rankP[T[1]].r>=2&&rankP[T[2]].r>=2)yes=true;
    if(!yes)return;
    ++hard[s];++profiles[s][Z.size()];
    std::vector<unsigned> X0{s,unsigned(Z.size())};
    for(unsigned e=0;e<7;e++){
     unsigned z=0;for(unsigned i=0;i<K.size();i++)for(unsigned j=0;j<Z.size();j++)z|=(X[K[i]][Z[j]]>>e&1)<<(i*Z.size()+j);
     X0.push_back(z);
    }
    ++distinct[X0];
   };eval(eval,0);
  };
  for(unsigned d=0;d<=3;d++)branch(branch,d,1);
 }
 std::cout<<"invertible right roots "<<roots<<" hard profiles "<<distinct.size()<<'\n';
 for(unsigned i=1;i<=4;i++){
  std::cout<<"dim "<<i<<" left tested "<<visited[i]<<" hard "<<hard[i]<<" right dim histogram";
  for(unsigned j=1;j<=7;j++)if(profiles[i][j])std::cout<<' '<<j<<':'<<profiles[i][j];
  std::cout<<'\n';
 }
 for(auto &[X,c]:distinct){
  std::cout<<"tensor";for(unsigned x:X)std::cout<<' '<<x;std::cout<<" roots "<<c<<'\n';
 }
}
