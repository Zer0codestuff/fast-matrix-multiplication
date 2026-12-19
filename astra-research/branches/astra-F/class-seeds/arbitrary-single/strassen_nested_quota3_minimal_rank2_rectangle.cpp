// q3,k7: exact rank-two corrective incidence completion on an eight-slot output rectangle.
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;using Leaf=std::array<U,7>;
struct Pt{unsigned a,b,c;};
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> word{};
std::array<std::array<unsigned char,16>,16>D{};
Leaf block(unsigned a,unsigned b){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(a>>(4*i))&15][(b>>(4*j))&15];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
struct Rect{std::array<unsigned,3>I;unsigned E,hole;std::array<W,3> avail;std::vector<U> outcomes;};
using Masks=std::array<W,4>;
struct Slots{std::array<std::array<unsigned char,128>,36> choice;W avail;};
unsigned rank4(unsigned mask){unsigned p[4]={},n=0;while(mask){unsigned x=__builtin_ctz(mask);mask&=mask-1;while(x){unsigned i=31-__builtin_clz(x);if(!p[i]){p[i]=x;++n;break;}x^=p[i];}}return n;}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=2)return 1;
 std::array<U,16>P{};std::array<unsigned,16>idx{};std::array<Pt,7>F;
 for(unsigned i=0;i<7;i++){
   unsigned a,b,c;if(!(std::cin>>a>>b>>c))return 2;F[i]={a,b,c};U x=mat(a,b);unsigned y=1<<i;
   while(x){unsigned h=31-__builtin_clz(x);if(!P[h]){P[h]=x;idx[h]=y;break;}x^=P[h];y^=idx[h];}
   if(!x)return 3;
 }
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  U x=mat(a,b);unsigned y=0;
  for(int j=15;j>=0;j--)if((x>>j&1)&&P[j]){x^=P[j];y^=idx[j];}D[a][b]=y;
 }
 unsigned n;std::cin>>n;if(n!=36)return 4;
 std::array<std::array<Pt,7>,36> Gauges;
 for(unsigned u=0;u<n;u++){
  std::array<U,7>X;for(unsigned j=0;j<7;j++){auto&t=Gauges[u][j];std::cin>>t.a>>t.b>>t.c;X[j]=mat(t.a,t.b);}
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=X[j];if(members[x]>>u&1)return 5;members[x]|=W(1)<<u;word[u][x]=q;}
 }
 std::vector<std::array<unsigned,3>> Lines,E;
 for(unsigned i=0;i<7;i++)for(unsigned j=i+1;j<7;j++)for(unsigned k=j+1;k<7;k++)if(!(F[i].c^F[j].c^F[k].c))Lines.push_back({i,j,k});
 for(unsigned x=1;x<16;x++)for(unsigned y=x+1;y<16;y++)if((x^y)>y)E.push_back({x,y,x^y});
 if(Lines.size()!=3||E.size()!=35)return 6;
 std::vector<Slots>data(4*E.size());std::vector<Rect>R;
 for(unsigned e=0;e<E.size();e++)for(unsigned h=0;h<4;h++){
  auto&S=data[4*e+h];S.avail=0;
  for(unsigned g=0;g<36;g++){
    std::array<int,3>J{-1,-1,-1};bool ok=true;
    for(unsigned j=0;j<3;j++)if(j!=h){for(unsigned k=0;k<7;k++)if(Gauges[g][k].c==E[e][j])J[j]=k;if(J[j]<0)ok=false;}
    auto&W0=S.choice[g];W0.fill(255);if(!ok)continue;S.avail|=W(1)<<g;
    for(unsigned x=0;x<128;x++)for(unsigned l=0;l<4;l++){
      bool yes=true;for(unsigned j=0;j<3;j++)if(j!=h)if(((x>>J[j])&1)!=(__builtin_popcount(l&(j+1))&1)){yes=false;break;}
      if(yes){if(W0[x]!=255)return 7;W0[x]=l;}
    }
  }
 }
 for(auto L:Lines)for(unsigned e=0;e<E.size();e++)for(unsigned h=0;h<9;h++){
  std::array<W,3>A;bool ok=true;for(unsigned j=0;j<3;j++){A[j]=data[4*e+(h/3==j?h%3:3)].avail;if(!A[j])ok=false;}
  if(ok)R.push_back({L,e,h,A,std::vector<U>(36*36*36)});
 }
 std::ifstream I(argv[1]);unsigned a,b,c,d;std::array<W,3>q;std::set<Leaf>S;
 while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){auto X=block(a,b),Y=block(c,d);for(unsigned i=0;i<7;i++)X[i]^=Y[i];S.insert(X);}
 std::set<U>Xs;for(auto u:S)for(U x:u)Xs.insert(x);std::array<unsigned,65536>Id{};unsigned ptr=0;for(U x:Xs)Id[x]=ptr++;
 std::vector<std::array<Masks,140>>cache(Xs.size());
 for(U x:Xs){W h=members[x];for(unsigned j=0;j<data.size();j++){
    const auto&X=data[j];auto&M=cache[Id[x]][j];M.fill(0);
    for(W u=h&X.avail;u;u&=u-1){const auto g=__builtin_ctzll(u);unsigned l=X.choice[g][word[g][x]];if(l<4)M[l]|=W(1)<<g;}
 }}
 std::cerr<<"rank2 matrices "<<S.size()<<" inner-variety "<<Xs.size()<<" rectangles "<<R.size()<<'\n';
 W updates=0,steps=0;
 for(const auto&V:S){
  std::array<unsigned,7>K;for(unsigned i=0;i<7;i++)K[i]=Id[V[i]];
  for(auto &X:R){
   const auto&A=cache[K[X.I[0]]][4*X.E+(X.hole/3==0?X.hole%3:3)];
   const auto&B=cache[K[X.I[1]]][4*X.E+(X.hole/3==1?X.hole%3:3)];
   const auto&C=cache[K[X.I[2]]][4*X.E+(X.hole/3==2?X.hole%3:3)];
   for(unsigned a=0;a<4;a++)if(A[a])for(unsigned b=0;b<4;b++)if((a||b)&&B[b]&&C[a^b]){
    ++steps;const U q=1<<(a+4*b);
    for(W u=A[a];u;u&=u-1){unsigned t=__builtin_ctzll(u)*36*36;
     for(W v=B[b];v;v&=v-1){unsigned r=t+__builtin_ctzll(v)*36;
      for(W z=C[a^b];z;z&=z-1){X.outcomes[r+__builtin_ctzll(z)]|=q;++updates;}
     }
    }
   }
  }
 }
 std::array<W,5>hi{};W good=0;unsigned number=0;
 for(auto &X:R){
  std::array<W,5> H{};
  for(W u=X.avail[0];u;u&=u-1){unsigned t=__builtin_ctzll(u)*36*36;
   for(W v=X.avail[1];v;v&=v-1){unsigned r=t+__builtin_ctzll(v)*36;
    for(W z=X.avail[2];z;z&=z-1){unsigned k=__builtin_ctzll(z);auto w=X.outcomes[r+k];const unsigned height=rank4(w);++H[height];++hi[height];++good;
     if(height>=4&&number<10000){++number;std::cout<<"full "<<X.I[0]<<' '<<X.I[1]<<' '<<X.I[2]<<' '<<E[X.E][0]<<' '<<E[X.E][1]<<' '<<E[X.E][2]<<' '<<X.hole<<' '<<t/(36*36)<<' '<<(r-t)/36<<' '<<k<<' '<<w<<'\n';}
    }
   }
  }
  std::cout<<"profile "<<X.I[0]<<' '<<X.I[1]<<' '<<X.I[2]<<' '<<X.E<<' '<<X.hole;for(W n:H)std::cout<<' '<<n;std::cout<<'\n';
 }
 std::cerr<<"evaluation "<<steps<<' '<<updates<<" compatible rectangles "<<good<<" rank2-RHS span";for(unsigned k=0;k<5;k++)std::cerr<<' '<<k<<':'<<hi[k];std::cerr<<'\n';
}
