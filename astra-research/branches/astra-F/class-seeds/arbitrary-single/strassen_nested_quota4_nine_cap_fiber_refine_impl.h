using Leaf=std::array<U,7>;using D=std::array<U,2>;using Two=std::array<D,2>;using Q=std::array<W,3>;using G4=std::array<W,4>;
struct Full{Leaf X;unsigned p;std::array<Two,3> ends;};
std::array<W,65536> gm{};
std::array<unsigned,7> OA,OB;
std::array<std::array<unsigned,16>,16> Miss;
constexpr auto All36=(W(1)<<36)-1;
std::array<U,16> full(const Leaf &X){
 std::array<U,16>M{};
 for(unsigned e=0;e<7;e++)for(unsigned i=0;i<4;i++)if(OA[e]>>i&1)for(unsigned j=0;j<4;j++){
  const unsigned nib=(X[e]>>(4*j))&15;
  for(unsigned k=0;k<4;k++)if(OB[e]>>k&1)for(unsigned h=0;h<4;h++)if(nib>>h&1)M[4*j+i]^=1<<(4*h+k);
 }
 return M;
}
std::array<Two,3> ends(const Leaf &X){
 auto M=full(X);U a=0,b=0,c=0,d=0;
 for(U x:M)if(x){if(!a)a=x;else if(x!=a){b=x;break;}}
 assert(a&&b&&a!=b);
 for(unsigned i=0;i<16;i++){
  if(M[i]==a||M[i]==(a^b))c|=1<<i;
  if(M[i]==b||M[i]==(a^b))d|=1<<i;
  assert(M[i]==((c>>i&1?a:0)^(d>>i&1?b:0)));
 }
 assert(c&&d&&c!=d);
 return {{{D{c,a},D{d,b}},{D{U(c^d),a},D{d,U(a^b)}},{D{c,U(a^b)},D{U(c^d),b}}}};
}
Q quotient(D T){
 const auto [a,b]=T;Q x{};
 for(unsigned r=0;r<4;r++)for(unsigned s=0;s<4;s++){
  unsigned n=9*(4*r+s),i=n>>6,h=n&63;const W z=Miss[(a>>(4*r))&15][(b>>(4*s))&15];
  x[i]|=z<<h;if(h>55)x[i+1]|=z>>(64-h);
 }
 return x;
}
Leaf blocks(D T){
 const auto [a,b]=T;Leaf X{};
 Lin S;for(unsigned e=0;e<7;e++)S.add(mat(OA[e],OB[e]),1<<e);
 for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  auto [z,x]=S.get(mat(a>>(4*i)&15,b>>(4*j)&15));
  for(unsigned e=0;e<7;e++)if(x>>e&1)X[e]|=1<<(4*i+j);
 }
 return X;
}
G4 common(const Leaf &A,const Leaf &B,const std::array<unsigned,4>&O,G4 G){
 for(unsigned i=0;i<4;i++)G[i]&=gm[A[O[i]]^B[O[i]]];return G;
}
bool live(G4 G){for(auto x:G)if(!x)return false;return true;}
bool separate(D a,D b){return a[0]!=b[0]&&a[1]!=b[1];}
struct Node{Two end;Q q;unsigned p;const Leaf *X;};
struct Cases{
 W seeds=0,cores=0,steps=0,tests=0;bool stop=false,yes=false;
 std::array<D,9> witness{};std::array<unsigned,4> gauge{};std::array<unsigned,5> eval{};
};
// Earliest stopping is explicit: finding an exact necessary-core, or one declared budget, never a no.
Cases solve(const std::vector<Full>&M,unsigned ell,const std::array<U,3>&IH,const std::array<unsigned,3>&E,const std::array<unsigned,4>&O,const std::array<unsigned,3>&G,const std::array<U,1024>&evalmask,const std::array<std::array<U,128>,3>&pack,W BUDGET){
 Cases S;std::vector<Node>N;std::array<bool,32> available{};
 for(const auto&m:M){
  available[m.p]=true;
  for(auto p:m.ends){
   const auto q=quotient(p[0]);assert(q==quotient(p[1]));
   const auto A=blocks(p[0]),B=blocks(p[1]);
   for(unsigned e=0;e<7;e++)assert((A[e]^B[e])==m.X[e]);
   N.push_back(Node{p,q,m.p,&m.X});
  }
 }
 std::array<std::array<Leaf,2>,3> retained{};
 std::array<std::array<D,2>,3> R{};std::array<Q,4> RS{};std::array<D,9>T{};
 for(unsigned i=0;i<N.size()&&!S.stop&&!S.yes;i++){
  if(!available[N[i].p^ell])continue;
  const auto &A=N[i];
  for(unsigned j=i+1;j<N.size()&&!S.stop&&!S.yes;j++){
   if((A.p^N[j].p)!=ell)continue;const auto &B=N[j];
   if(A.q!=B.q)continue;
   int aa=-1,bb=-1;
   for(int a=0;a<2;a++)for(int b=0;b<2;b++)if(A.end[a]==B.end[b]){aa=a;bb=b;}
   if(aa<0)continue;
   D s=A.end[aa],x=A.end[aa^1],y=B.end[bb^1];
   if(!separate(x,y))continue;
   const auto G0=common(*A.X,*B.X,O,{All36,All36,All36,All36});if(!live(G0))continue;
   // This anchor is a real same-class pair; shared t lies in a different true class in any candidate.
   ++S.seeds;T[0]=x;T[1]=y;T[2]=s;RS[0]=A.q;
   std::vector<std::pair<unsigned,G4>> choices;
   for(unsigned k=0;k<N.size();k++){
    const auto &n=N[k];if(n.q==A.q||n.p==A.p||n.p==B.p)continue;
    bool ok=true;for(auto t:n.end)for(unsigned z=0;z<3;z++)if(!separate(t,T[z]))ok=false;
    if(!ok)continue;
    const auto G1=common(*A.X,*n.X,O,G0);if(!live(G1))continue;
    choices.emplace_back(k,G1);
   }
   auto rec=[&](auto &self,unsigned depth,unsigned lo,G4 go,Lin L,std::array<unsigned,5> ev)->void{
    if(S.yes||S.stop)return;
    if(++S.steps>BUDGET){S.stop=true;return;}
    if(depth==3){
     ++S.cores;
     // Pick one representative from each fiber; XOR eight eligible four-subsets.
     for(unsigned k=0;k<8;k++){
      ++S.tests;
      auto X=blocks(T[0]);
      for(unsigned j=0;j<3;j++){const auto Z=blocks(R[j][k>>j&1]);for(unsigned e=0;e<7;e++)X[e]^=Z[e];}
      W g[4];bool ok=true;
      for(unsigned j=0;j<4;j++)if(!(g[j]=go[j]&gm[X[O[j]]])){ok=false;break;}
      if(!ok)continue;
      unsigned p=0;
      for(unsigned j=0;j<3;j++){
       if(res[G[j]][X[E[j]]])ok=false;
       p|=pack[j][word[G[j]][X[E[j]]]];
      }
      if(!ok||evalmask[p]==1024)continue;
      const unsigned zz=evalmask[p];auto H=L;
      if(!H.add(zz))continue;
      // Universe of four fibers, one output compatibility basis, true relation rank five.
      assert(H.r==5);S.yes=true;
      S.witness=T;for(unsigned i=0;i<4;i++)S.gauge[i]=__builtin_ctzll(g[i]);ev[4]=zz;S.eval=ev;
      return;
     }
     return;
    }
    for(unsigned u=lo;u<choices.size()&&!S.stop&&!S.yes;u++){
     const auto [k,G1]=choices[u];const auto &n=N[k];
     const unsigned pi=n.p^A.p;auto H=L;if(!H.add(pi))continue;
     G4 gt;for(unsigned i=0;i<4;i++)gt[i]=go[i]&G1[i];if(!live(gt))continue;
     bool ok=true;
     for(unsigned j=0;j<=depth;j++)if(n.q==RS[j])ok=false;
     if(depth==2)for(unsigned j=0;j<3;j++)if(n.q[j]!=(RS[0][j]^RS[1][j]^RS[2][j]))ok=false;
     for(auto t:n.end)for(unsigned z=3;z<3+2*depth;z++)if(!separate(t,T[z]))ok=false;
     if(!ok)continue;
     RS[depth+1]=n.q;R[depth]=n.end;T[3+2*depth]=n.end[0];T[4+2*depth]=n.end[1];ev[1+depth]=pi;
     self(self,depth+1,u+1,gt,H,ev);
    }
   };
   Lin LL;assert(LL.add(ell));rec(rec,0,0,G0,LL,{ell,0,0,0,0});
  }
 }
 return S;
}
