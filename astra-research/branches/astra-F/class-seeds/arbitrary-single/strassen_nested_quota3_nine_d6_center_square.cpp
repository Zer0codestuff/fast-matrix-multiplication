// Exact relaxed-gauge rank-two correction incidence atlas for dimension-five nine-slot footprints.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint16_t;using W=uint64_t;
using Leaf=std::array<U,7>;
struct Pt{unsigned a,b,c;};
std::array<std::array<unsigned,16>,16>D;
std::array<std::array<Pt,7>,36> G;
std::array<unsigned,7>C,OA,OB;
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> coords{};
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
Leaf block(unsigned a,unsigned b){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(a>>(4*i))&15][(b>>(4*j))&15];while(w){unsigned k=__builtin_ctzll(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
struct Lin{
 std::array<unsigned,16>P{},coord{};
 unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;coord[t]=y;++r;return true;}x^=P[t];y^=coord[t];}return false;}
 unsigned encode(unsigned x) const{unsigned y=0;while(x){const unsigned t=31-__builtin_clz(x);if(!P[t])std::abort();x^=P[t];y^=coord[t];}return y;}
};
struct Loc{
 unsigned Pattern=0;
 std::vector<unsigned> sels;
 std::array<unsigned char,36> remap{};
 std::vector<std::vector<unsigned>> choices; // distinct target patterns, indexed by blocks later
};
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=6&&argc!=7)return 1;
 Lin Out;
 for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;C[i]=c;OA[i]=a;OB[i]=b;if(!Out.add(mat(a,b),1<<i))return 2;}
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  unsigned y=0,x=mat(a,b);for(int j=15;j>=0;j--)if((x>>j&1)&&Out.P[j]){x^=Out.P[j];y^=Out.coord[j];}D[a][b]=y;
 }
 unsigned n;std::cin>>n;if(n!=36)return 3;
 for(unsigned i=0;i<n;i++){
  std::array<U,7>B;for(unsigned j=0;j<7;j++){auto&t=G[i][j];std::cin>>t.a>>t.b>>t.c;B[j]=mat(t.a,t.b);}
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=B[j];if(members[x]>>i&1)return 4;members[x]|=W(1)<<i;coords[i][x]=q;}
 }

 using MM=std::array<W,7>;using Point=uint32_t;
 struct Opt{Point p,q,r,s,t;unsigned v,w,z;MM g;};
 struct Prof{std::array<unsigned,7> foot;unsigned orb,span;std::vector<Opt> options;};
 std::vector<Prof> Cases;
 std::set<Point> anchors;
 std::set<unsigned> LA,LB;
 std::ifstream O(argv[2]);std::string line,tag;
 while(std::getline(O,line)){
  std::istringstream V(line);V>>tag;
  if(tag=="profile"){
   Prof Q{};for(unsigned &x:Q.foot)V>>x;unsigned n=0;if(!(V>>Q.orb>>n))return 25;Q.span=6;Q.options.reserve(n);Cases.push_back(Q);
  }else if(tag=="central"){
   Opt A;V>>A.p>>A.q>>A.r>>A.s>>A.t>>A.v>>A.w>>A.z;for(W &u:A.g)V>>u;
   if(!V)return 24;
   Cases.back().options.push_back(A);
   for(Point p:{A.p,A.r}){anchors.insert(p);LA.insert(p>>16);LB.insert(p&65535);}

  }else return 9;
 }
 std::map<Point,std::pair<unsigned,U>> relaxed_zero;
 auto pack=[](unsigned a,unsigned b){unsigned x=0;for(unsigned i=0;i<4;i++)if(b>>i&1)x|=a<<(4*i);return x;};
 for(unsigned e=0;e<7;e++)for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++)
  relaxed_zero.emplace((pack(OA[e],a)<<16)|pack(OB[e],b),std::make_pair(e,mat(a,b)));
 std::array<std::map<U,std::vector<unsigned>>,7> once;
 std::vector<Leaf> allrank2;
 std::ifstream W2(argv[5]);Leaf L2;
 while(W2>>L2[0]>>L2[1]>>L2[2]>>L2[3]>>L2[4]>>L2[5]>>L2[6]){
  int bad=-1;
  for(unsigned e=0;e<7;e++)if(!members[L2[e]]){if(bad>=0)return 13;bad=e;}
  for(unsigned e=0;e<7;e++)if(bad<0||int(e)==bad)once[e][L2[e]].push_back(allrank2.size());
  allrank2.push_back(L2);
 }
 if(allrank2.size()!=994704)return 14;
 struct Move{unsigned kind;std::array<unsigned,4>A,B;std::array<unsigned,7>P;};
 struct Transport{Point rep;std::array<unsigned,7>P;uint32_t key;};
 std::map<Point,Transport> trans;
 std::map<uint32_t,std::vector<U>> blockmoves;
 auto f4=[](unsigned x,const std::array<unsigned,4>&F){unsigned z=0;for(;x;x&=x-1)z^=F[__builtin_ctz(x)];return z;};
 auto full=[&](unsigned x,const std::array<unsigned,4>&F,bool outer){
  unsigned z=0;
  if(outer){for(unsigned j=0;j<4;j++)z|=f4((x>>(4*j))&15,F)<<(4*j);}
  else for(unsigned j=0;j<4;j++)for(unsigned u=F[j];u;u&=u-1)z^=((x>>(4*j))&15)<<(4*__builtin_ctz(u));
  return z;
 };
 if(argc==7){
  std::ifstream M(argv[6]);unsigned t;M>>t;std::vector<Move> moves(t);
  for(auto &m:moves){
   M>>m.kind;for(unsigned &x:m.A)M>>x;for(unsigned &x:m.B)M>>x;for(unsigned &x:m.P)M>>x;
   Lin A,B;for(unsigned x:m.A)A.add(x);for(unsigned x:m.B)B.add(x);if(A.r!=4||B.r!=4)return 16;
   for(unsigned e=0;e<7;e++){
    if(m.P[e]>=7)return 17;
    if(m.kind&&(f4(OA[e],m.A)!=OA[m.P[e]]||f4(OB[e],m.B)!=OB[m.P[e]]))return 18;
    if(!m.kind&&m.P[e]!=e)return 19;
   }
   if(!m.kind){
    for(auto g:G){
     std::set<U> S;for(auto u:g)S.insert(mat(f4(u.a,m.A),f4(u.b,m.B)));
     bool has=false;for(auto h:G){std::set<U>D;for(auto u:h)D.insert(mat(u.a,u.b));if(D==S)has=true;}
     if(!has)return 20;
    }
   }
  }
  unsigned a,b,c,d,k;
  while(M>>a>>b>>c>>d>>k){
   std::array<unsigned,4>A{1,2,4,8},B{1,2,4,8};
   std::array<unsigned,7>P{0,1,2,3,4,5,6};
   unsigned x=c,y=d;
   for(unsigned i=0;i<k;i++){
    unsigned j;M>>j;if(j>=moves.size())return 21;
    const auto &m=moves[j];x=full(x,m.A,m.kind);y=full(y,m.B,m.kind);
    if(m.kind)for(unsigned &e:P)e=m.P[e];
    else {for(unsigned &u:A)u=f4(u,m.A);for(unsigned &u:B)u=f4(u,m.B);}
   }
   if(x!=a||y!=b)return 22;
   unsigned x0=0,y0=0;for(unsigned j=0;j<4;j++){x0|=A[j]<<(4*j);y0|=B[j]<<(4*j);}
   uint32_t key=(x0<<16)|y0;
   trans.emplace((a<<16)|b,Transport{(c<<16)|d,P,key});
   if(!blockmoves.count(key)){
    std::vector<U>M(65536);
    for(unsigned u=0;u<65536;u++)if(members[u]){
     U v=0;for(unsigned j=0;j<4;j++)v^=mat(A[j],f4((u>>(4*j))&15,B));
     if(!members[v])return 23;
     M[u]=v;
    }
    blockmoves.emplace(key,std::move(M));
   }
  }
 }
 std::map<Point,bool> whole;
 std::ifstream H(argv[4]);
 while(std::getline(H,line)){
  std::istringstream V(line);V>>tag;if(tag!="anchor")continue;
  unsigned a,b;V>>a>>b;bool ok=false;
  while(V>>tag)if(tag=="complete"){int y;V>>y;ok=y==1;break;}
  whole[(a<<16)|b]=ok;
 }
 std::map<Point,std::vector<Leaf>> high;std::ifstream T(argv[3]);unsigned a,b,c,d;std::array<W,3>q;
 while(T>>a>>b){Leaf X;for(U &u:X)T>>u;high[(a<<16)|b].push_back(X);}
 std::map<unsigned,std::set<Leaf>> lowL,lowR;
 std::ifstream I(argv[1]);
 while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){
  bool bad=true;for(unsigned u:{a,c,a^c})if(LA.count(u))bad=false;
  for(unsigned u:{b,d,b^d})if(LB.count(u))bad=false;
  if(bad)continue;
  Leaf X=block(a,b),Y=block(c,d);for(unsigned i=0;i<7;i++)X[i]^=Y[i];
  for(unsigned u:{a,c,a^c})if(LA.count(u))lowL[u].insert(X);
  for(unsigned u:{b,d,b^d})if(LB.count(u))lowR[u].insert(X);
 }
 std::cerr<<"geometry "<<Cases.size()<<" anchors "<<anchors.size()<<" rank3 completed "<<high.size()<<'\n';
 struct Edge{Point a,b;unsigned v;MM g;};
 struct Graph{std::vector<Edge>E;std::unordered_map<Point,std::vector<unsigned>>M;bool whole;};
 auto join=[](const MM&A,const MM&B,MM&C){for(unsigned e=0;e<7;e++){C[e]=A[e]&B[e];if(!C[e])return false;}return true;};
 auto cols=[&](const Leaf&X,Point p){
  std::array<unsigned,16>A;
  for(unsigned z=0;z<16;z++)A[z]=bool(p>>z&1)?p>>16:0;
  for(unsigned e=0;e<7;e++)for(unsigned j=0;j<4;j++)for(unsigned k=0;k<4;k++)if(X[e]>>(4*j+k)&1){
   for(unsigned v=OB[e];v;v&=v-1)A[4*k+__builtin_ctz(v)]^=OA[e]<<(4*j);
  }
  return A;
 };
 auto split=[&](const Leaf&X,Point p){
  const auto C=cols(X,p);
  unsigned a=0,b=0;
  for(unsigned u:C)if(u){if(!a)a=u;else if(!b&&u!=a)b=u;else if(b&&u!=a&&u!=b&&u!=(a^b))return std::vector<std::pair<Point,Point>>{};}
  std::vector<std::pair<Point,Point>> L;
  if(!a||!b)return L;
  std::array<unsigned,3>A{a,b,a^b};std::sort(A.begin(),A.end());
  for(unsigned i=0;i<3;i++)for(unsigned j=i+1;j<3;j++){
   unsigned x=0,y=0;
   for(unsigned k=0;k<16;k++){
    const unsigned u=C[k];if(u==A[i]||u==(A[i]^A[j]))x|=1u<<k;
    if(u==A[j]||u==(A[i]^A[j]))y|=1u<<k;
   }
   if(!x||!y)std::abort();
   L.emplace_back((A[i]<<16)|x,(A[j]<<16)|y);
  }
  return L;
 };
 auto share=[](Point a,Point b){return (a>>16)==(b>>16)||(a&65535)==(b&65535);};
 W done=0,proven=0,untested=0,hits=0;
 for(const auto&A:Cases){
  Lin H;
  auto embed=[&](unsigned e,unsigned v){unsigned z=0;for(unsigned j=0;j<4;j++)if(C[e]>>j&1)z|=v<<(4*j);return z;};
  for(unsigned e=0;e<7;e++)for(unsigned u=A.foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  if(H.r!=6)return 5;
  std::array<std::array<unsigned,64>,7> req{};
  std::array<std::array<unsigned,36>,7> allowed{};
  std::array<std::array<std::vector<unsigned>,36>,7> gam;
  for(unsigned e=0;e<7;e++){
   std::vector<unsigned> pos;
   for(unsigned u=A.foot[e];u;u&=u-1)pos.push_back(H.encode(embed(e,__builtin_ctz(u))));
   for(unsigned l=1;l<64;l++){unsigned p=0;for(unsigned j=0;j<pos.size();j++)p|=(__builtin_popcount(pos[j]&l)&1)<<j;req[e][l]=p;}
   for(unsigned g=0;g<36;g++){
    bool ok=true;
    for(unsigned u=A.foot[e];u;u&=u-1){
     const unsigned v=__builtin_ctz(u);unsigned j=0;while(j<7&&G[g][j].c!=v)++j;
     if(j==7){ok=false;break;}gam[e][g].push_back(j);
    }
    allowed[e][g]=ok;
   }
  }
  using Pat=std::array<W,64>;
  struct Inc{Pat B{};W loc=0;};
  std::array<std::unordered_map<U,Inc>,7> Local;
  auto getloc=[&](unsigned e,U x)->const Inc&{
   auto i=Local[e].find(x);if(i!=Local[e].end())return i->second;
   Inc B;for(W a=members[x];a;a&=a-1){
    const unsigned g=__builtin_ctzll(a);if(!allowed[e][g])continue;
    const unsigned q=coords[g][x];unsigned v=0;
    for(unsigned j=0;j<gam[e][g].size();j++)v|=(q>>gam[e][g][j]&1)<<j;
    for(unsigned l=1;l<64;l++)if(req[e][l]==v){B.B[l]|=W(1)<<g;B.loc|=W(1)<<l;}
   }
   return Local[e].emplace(x,B).first->second;
  };
  auto loc=[&](unsigned e,U x)->const Pat&{return getloc(e,x).B;};
  std::array<unsigned,7> order;for(unsigned i=0;i<7;i++)order[i]=i;
  std::sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return __builtin_popcount(A.foot[a])>__builtin_popcount(A.foot[b]);});
  struct FarHash{size_t operator()(const Leaf&X)const{
   W h=0x9e3779b97f4a7c15ULL;for(U y:X)h=(h^(y+0xe7037ed1a0b428dbULL))*0xa0761d6478bd642fULL;return h^(h>>23);
  }};
  auto get=[&](unsigned e, const Graph&G, unsigned k){return e==G.E[k].a?G.E[k].b:G.E[k].a;};
  std::map<Point,Graph> graphs;
  W edges=0,tri=0,candidate_option_pairs=0,edge_squares=0,compatible=0;bool incomplete=false;
  auto graph=[&](Point p)->Graph&{
   if(auto i=graphs.find(p);i!=graphs.end())return i->second;
   Graph T;T.whole=whole.count(p)&&whole[p];
   std::unordered_set<Leaf,FarHash> unique;unique.reserve(8192);
   auto visit=[&](const Leaf&X){
    if(!unique.insert(X).second)return;
    std::array<const Pat*,7>L;
    W can=~W(1);
    for(unsigned e:order){const auto &U=getloc(e,X[e]);can&=U.loc;L[e]=&U.B;if(!can)return;}
    const auto E=split(X,p);if(E.empty())return;
    for(auto [a,b]:E)for(W w=can;w;w&=w-1){
     const unsigned v=__builtin_ctzll(w);MM M;for(unsigned e=0;e<7;e++)M[e]=(*L[e])[v];
     bool ext=true;
     for(Point p:{a,b})if(auto z=relaxed_zero.find(p);z!=relaxed_zero.end()){
      const auto [e,R]=z->second;M[e]&=~members[R];if(!M[e]){ext=false;break;}
     }
     if(!ext)continue;
     const unsigned i=T.E.size();T.E.push_back({a,b,v,M});T.M[a].push_back(i);T.M[b].push_back(i);
    }
   };
   if(auto z=relaxed_zero.find(p);z!=relaxed_zero.end()){
    const auto [e,R]=z->second;T.whole=true;
    for(const auto &[u,L]:once[e])if(members[u^R])for(unsigned i:L){auto X=allrank2[i];X[e]^=R;visit(X);}
   }else{
    if(auto u=trans.find(p);u!=trans.end()){
     const auto &t=u->second;
     T.whole=whole.count(t.rep)&&whole[t.rep];
     const auto&M=blockmoves.at(t.key);
     if(auto i=high.find(t.rep);i!=high.end())for(const auto &X:i->second){
      Leaf Y;for(unsigned e=0;e<7;e++)Y[t.P[e]]=M[X[e]];
      visit(Y);
     }
    }else if(auto i=high.find(p);i!=high.end())for(const auto &X:i->second)visit(X);
    for(const auto& X:lowL[p>>16])visit(X);
    for(const auto& X:lowR[p&65535])visit(X);
   }
   edges+=T.E.size();
   incomplete|=!T.whole;
   return graphs.emplace(p,std::move(T)).first->second;
  };

  std::array<unsigned,64> val{};
  for(unsigned u=0;u<64;u++){
   unsigned j=0;
   for(unsigned e=0;e<7;e++)for(unsigned f=A.foot[e];f;f&=f-1){
    const unsigned p=H.encode(embed(e,__builtin_ctz(f)));
    val[u]|=(__builtin_popcount(u&p)&1)<<j++;
   }
  }
  std::array<int,1024> enc;enc.fill(-1);for(unsigned u=0;u<64;u++)enc[val[u]]=u;
  std::map<Point,unsigned> refs;
  for(const auto&P:A.options){refs[P.p]++;refs[P.r]++;}
  bool square=false;
  for(const auto&P:A.options){
   if(square)break;
   const auto& F=graph(P.p);
   const auto& G0=graph(P.r);
   const unsigned p=enc[P.v],q=enc[P.w],r=enc[P.z];
   assert(p<64&&q<64&&r<64&&p&&q&&r);
   Lin S;S.add(p);S.add(q);S.add(r);assert(S.r==3);
   auto allowed_point=[&](Point p){return p!=P.p&&p!=P.q&&p!=P.r&&p!=P.s&&p!=P.t;};
   struct View{std::vector<unsigned> E;std::unordered_map<Point,std::vector<unsigned>> M;W cov=0;};
   auto view=[&](const Graph &F){
    View V;
    for(unsigned i=0;i<F.E.size();i++){
     const auto&e=F.E[i];if(!allowed_point(e.a)||!allowed_point(e.b))continue;
     Lin X=S;if(!X.add(e.v))continue;
     MM Z;if(!join(P.g,e.g,Z))continue;
     V.E.push_back(i);V.M[e.a].push_back(i);V.M[e.b].push_back(i);V.cov|=W(1)<<e.v;
    }
    return V;
   };
   auto U=view(F),V=view(G0);++candidate_option_pairs;
   Lin K=S;for(W z=U.cov|V.cov;z;z&=z-1)K.add(__builtin_ctzll(z));
   if(K.r>=6){
    unsigned overlap=0;for(auto &[p,q]:U.M)if(V.M.count(p)&&++overlap==4)break;
    if(overlap>=4)for(auto rid:U.E){
     if(square)break;
     const auto &e=F.E[rid];
     Lin Z=S;if(!Z.add(e.v))continue;
     auto u=V.M.find(e.a),v=V.M.find(e.b);
     if(u==V.M.end()||v==V.M.end())continue;
     MM AE;if(!join(P.g,e.g,AE))continue;
     for(auto t:u->second){
      if(square)break;
      const auto &h=G0.E[t];const Point c=(h.a==e.a?h.b:h.a);if(c==e.b||!U.M.count(c))continue;
      Lin X=Z;if(!X.add(h.v))continue;
      MM AH;if(!join(AE,h.g,AH))continue;
      for(auto s:v->second){
       if(square)break;
       const auto &n=G0.E[s];const Point d=(n.a==e.b?n.b:n.a);if(d==c||d==e.a||!U.M.count(d))continue;
       Lin Y=X;if(!Y.add(n.v))continue;
       MM AN;if(!join(AH,n.g,AN))continue;
       for(auto k:U.M.at(c)){
        const auto &w=F.E[k];if(w.a!=d&&w.b!=d)continue;
        ++edge_squares;if(w.v!=(e.v^h.v^n.v))continue;
        MM AW;if(!join(AN,w.g,AW))continue;
        ++compatible;square=true;
        std::cout<<"witness";
        for(auto t:{P.p,P.q,P.r,P.s,P.t,e.a,e.b,c,d})std::cout<<' '<<t;
        for(auto u:{p,q,r,e.v,h.v,n.v})std::cout<<' '<<u;
        for(W g:AW)std::cout<<' '<<__builtin_ctzll(g);
        std::cout<<'\n';break;
       }
      }
     }
    }
   }
   for(Point p0:{P.p,P.r})if(!--refs[p0])graphs.erase(p0);
  }

  done+=A.orb;
  if(square)hits+=A.orb;else if(incomplete)untested+=A.orb;else proven+=A.orb;
  std::cout<<"profile";for(auto f:A.foot)std::cout<<' '<<f;
  std::cout<<' '<<A.orb<<' '<<A.span<<' '<<A.options.size()<<' '<<graphs.size()<<' '<<incomplete<<' '<<candidate_option_pairs<<' '<<edges<<' '<<edge_squares<<' '<<compatible<<' '<<square<<'\n'<<std::flush;
 }
 std::cerr<<"total "<<done<<" no-square "<<proven<<" untested "<<untested<<" relaxed witnesses "<<hits<<'\n';
}
