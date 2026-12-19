#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <chrono>
using U=uint32_t;using Z=uint64_t;
struct B256{
 std::array<Z,4>x{};
 operator bool()const{return x[0]|x[1]|x[2]|x[3];}
 B256 operator^(B256 q)const{for(U j=0;j<4;j++)q.x[j]^=x[j];return q;}
 bool at(U i)const{return x[i>>6]>>(i&63)&1;}
 int high()const{for(int j=3;j>=0;j--)if(x[j])return 64*j+63-__builtin_clzll(x[j]);return -1;}
};
B256 dy(U u,U w){B256 q;for(U y=w;y;y&=y-1){U j=__builtin_ctz(y);q.x[j>>2]|=Z(u)<<(16*(j&3));}return q;}
struct Elim{
 std::array<B256,256>B{};std::array<U,256>C{};
 bool add(B256 x,U c=0){while(x){int k=x.high();if(B[k]){x=x^B[k];c^=C[k];}else{B[k]=x;C[k]=c;return true;}}return false;}
 std::pair<B256,U> rem(B256 x)const{
  U c=0;for(int k=x.high();k>=0;k--)if(x.at(k)&&B[k]){x=x^B[k];c^=C[k];}return {x,c};
 }
};
struct Small {
 std::array<U,32>B{},C{};
 bool add(U x,U c=0){while(x){unsigned i=31-__builtin_clz(x);if(B[i]){x^=B[i];c^=C[i];}else{B[i]=x;C[i]=c;return true;}}return false;}
 std::pair<U,U> rem(U x)const{
  U c=0;for(int i=x?31-__builtin_clz(x):-1;i>=0;i--)if((x>>i&1)&&B[i]){x^=B[i];c^=C[i];}return {x,c};
 }
};
struct Atom { U u,w,z,g; };
std::vector<std::array<U,5>> H[9];
void generate(U n){
 for(U i=0;i<n;i++)for(U j=i+1;j<n;j++)for(U k=j+1;k<n;k++)for(U t=k+1;t<n;t++)for(U s=t+1;s<n;s++){
  std::array<U,5>P={i,j,k,t,s};U b=0;for(U q:P)b|=1u<<q;
  std::vector<std::pair<U,U>>L;for(U p=0;p<5;p++)for(U q=0;q<P[p];q++)if(!(b>>q&1))L.emplace_back(p,q);
  for(U v=0;v<(1u<<L.size());v++){
   std::array<U,5>R;for(U a=0;a<5;a++)R[a]=1u<<P[a];
   for(U q=v;q;q&=q-1){auto [p,i0]=L[__builtin_ctz(q)];R[p]|=1u<<i0;}
   H[n].push_back(R);
  }
 }
}
int main(int argc,char**argv){
 unsigned N;std::cin>>N;auto start=std::chrono::steady_clock::now();unsigned secs=argc>1?atoi(argv[1]):50;
 generate(5);generate(6);generate(7);generate(8);assert(H[8].size()==97155&&H[7].size()==2667);
 for(unsigned sample=0;sample<N;sample++){
  unsigned n;std::cin>>n;std::vector<std::array<U,3>>T(n);for(auto&t:T)for(auto&x:t)std::cin>>x;
  std::array<B256,18>C{};Elim F;U d=0;
  for(auto t:T){
   auto p=dy(t[0],t[2]);if(F.add(p,1u<<d))d++;
   for(U c=t[1];c;c&=c-1)C[__builtin_ctz(c)]=C[__builtin_ctz(c)]^p;
  }
  assert(d>=23&&d<=30);
  Small D;std::array<U,18>Y{};unsigned r=0;
  for(U j=0;j<18;j++){auto[w,z]=F.rem(C[j]);assert(!w);Y[j]=z;r+=D.add(z);}
  assert(r==18);
  std::array<std::array<B256,16>,16>P{};
  for(U i=0;i<16;i++)for(U j=0;j<16;j++)P[i][j]=F.rem(dy(1u<<i,1u<<j)).first;
  std::array<B256,16>K{};std::vector<Atom>V;
  auto gcoord=[&](U x){U y=0,k=0;for(U j=0;j<d;j++)if(!D.B[j])y|=(x>>j&1)<<k++;return y;};
  for(U i=1;i<65536;i++){
   U toggle=__builtin_ctz(i),u=i^(i>>1);for(U j=0;j<16;j++)K[j]=K[j]^P[toggle][j];
   Elim G;std::vector<U> ker;
   for(U j=0;j<16;j++){
    auto [x,z]=G.rem(K[j]);if(x)G.add(x,z^(1u<<j));else ker.push_back(z^(1u<<j));
   }
   if(ker.empty())continue;
   for(U p=1;p<(1u<<ker.size());p++){
    U w=0;for(U q=p;q;q&=q-1)w^=ker[__builtin_ctz(q)];assert(w);
    auto [z,q]=F.rem(dy(u,w));assert(!z);V.push_back({u,w,q,gcoord(D.rem(q).first)});
   }
  }
  unsigned count=0,maxr=0;
  // Any rank23 cover has exactly five independent ACTUAL grade directions.
  std::map<U,U> mass;
  for(auto v:V)mass[v.g]++;
  std::vector<U> actual;for(auto [g,n]:mass)if(g)actual.push_back(g);
  std::array<U,5> choice{};
  std::set<std::array<U,5>> seen;
  uint64_t trials=0;bool found=false;
  auto visit=[&](const std::array<U,5>&U0){
   auto low=U0;
   Small K;for(U g:U0)if(!K.add(g))return;
   trials++;
   std::array<bool,4096>valid{};valid[0]=true;
   for(U z=1;z<32;z++){
    U b=0;for(U q=z;q;q&=q-1)b^=U0[__builtin_ctz(q)];valid[b]=true;
   }
   U nn=0;for(auto [g,z]:mass)if(valid[g])nn+=z;
   if(nn<23)return;
   std::array<U,5> key{};U n=0;
   for(U j=0;j<32;j++)if(K.B[j]){U q=K.B[j];for(U p=0;p<j;p++)if((q>>p&1)&&K.B[p])q^=K.B[p];key[n++]=q;}
   assert(n==5);if(!seen.insert(key).second)return;
   std::vector<Atom>A;for(auto v:V)if(valid[v.g])A.push_back(v);
   ++count;Small G;std::vector<Atom>basis;
   for(auto z:A)if(G.add(z.z,1u<<basis.size()))basis.push_back(z);
   assert(basis.size()<=23);maxr=std::max(maxr,unsigned(basis.size()));
   std::vector<U>coeff(basis.size(),0);
   bool hit=true;
   for(U q=0;q<18;q++){
    auto [r0,c]=G.rem(Y[q]);if(r0){hit=false;break;}
    for(U p=c;p;p&=p-1)coeff[__builtin_ctz(p)]|=1u<<q;
   }
   if(hit){
    std::cout<<"WIN "<<sample<<" "<<basis.size()<<"\n";
    for(unsigned i=0;i<basis.size();i++)std::cout<<"ATOM "<<basis[i].u<<" "<<coeff[i]<<" "<<basis[i].w<<"\n";
    found=true;
   }
  };
  auto walk=[&](auto &&self,U off,U k)->void{
   if(found)return;
   if(k==5){visit(choice);return;}
   for(U p=off;p+5-k<=actual.size()&&!found;p++){choice[k]=actual[p];self(self,p+1,k+1);}
  };
  walk(walk,0,0);if(found)return 0;
  std::cout<<"CHECK "<<sample<<" "<<n<<" "<<d<<" "<<V.size()<<" "<<actual.size()<<" "<<trials<<" "<<count<<" "<<maxr<<"\n"<<std::flush;
  if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>secs)break;
 }
}
