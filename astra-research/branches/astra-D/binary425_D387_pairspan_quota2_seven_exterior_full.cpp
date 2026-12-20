#define D384_LIBRARY
#include "binary425_D384_neutral_pairspan_quota2_three_exterior.cpp"
#include <unordered_map>
#include <unordered_set>
#include <fstream>
#include <string>
struct P7{
 array<uint16_t,13>P{};int r=0;
 void insert(unsigned v){while(v){int j=31-__builtin_clz(v);if(P[j])v^=P[j];else{P[j]=(uint16_t)v;++r;return;}}}
 void add(const P7&Q){for(auto x:Q.P)if(x)insert(x);}
};
struct Rec{V q;U z;unsigned a,b;};
struct Group385{V key;int begin,end;};
struct Hash128{size_t operator()(V v)const{return size_t(v)^((v>>64)*1315423911ULL);}};
struct Raw{
 array<V,33>S{};array<V,20>J{};
 vector<Rec>R;vector<Group385>G;unordered_map<V,int,Hash128>idx;
 Raw(const array<array<unsigned,3>,33>&F){
  R80 E;for(int i=0;i<33;i++){S[i]=dy(F[i][0],F[i][1]);E.insert(S[i],1ull<<i);for(int j=0;j<20;j++)if(F[i][2]>>j&1)J[j]^=S[i];}assert(E.r==33);
  for(int j=0;j<20;j++){V z=0;for(int k=0;k<2;k++)z|=V(1)<<(10*(2*(j%4)+k)+5*k+j/4);assert(J[j]==z);}
  for(unsigned a=1;a<256;a++)for(unsigned b=1;b<1024;b++){
   auto[q,z]=E.reduce(dy(a,b));if(q)R.push_back({q,z,a,b});
  }
  sort(R.begin(),R.end(),[](auto a,auto b){return a.q<b.q;});
  for(int i=0;i<int(R.size());){int j=i+1;while(j<int(R.size())&&R[j].q==R[i].q)j++;idx[R[i].q]=int(G.size());G.push_back({R[i].q,i,j});i=j;}
 }
 V lift(U z)const{V x=0;for(;z;z&=z-1)x^=S[__builtin_ctzll(z)];return x;}
};
struct Br{int anchor=-1;P7 D;unsigned q=0;};
struct G8{array<Br,8>B{};int maxr=0;};
struct Gate{
 const Raw&R;vector<U>Kcoords;E K,H;
 vector<unsigned>L;
 int goal=0;
 vector<G8>G;
 vector<int>productive,heavy;
 uint64_t np=0,nt=0,seenTri=0;
 vector<pair<int,int>>hit;
 Gate(const Raw&A,const vector<U>&V0,U keep,const array<U,20>&X):R(A){
  for(U z=keep;z;z&=z-1){U x=V0[__builtin_ctzll(z)];int r=K.r;K.ins(x);if(K.r!=r)Kcoords.push_back(x);}
  assert(K.r>=20&&K.r<30);goal=30-K.r;L.assign(1u<<(33-K.r),0);H=K;for(U x:X)H.ins(x);assert(H.r==30);
  for(unsigned u=0;u<L.size();u++){
   U w=0;unsigned i=0,j=0;
   for(int k=0;k<33;k++)if(!K.p[k])w|=U((u>>i++)&1)<<k;
   U v=H.rem(w);for(int k=0;k<33;k++)if(!H.p[k])L[u]|=((v>>k)&1)<<j++;
   assert(i==unsigned(33-K.r)&&j==3);
  }
  G.resize(R.G.size());
  for(int i=0;i<int(R.G.size());i++){
   auto& g=G[i];const auto& t=R.G[i];
   for(int j=t.begin;j<t.end;j++){
    const unsigned z=compress(R.R[j].z),l=L[z];auto&br=g.B[l];
    if(br.anchor<0)br.anchor=j,br.q=z;else br.D.insert(z^br.q);
    g.maxr=max(g.maxr,br.D.r);
   }
   if(g.maxr)productive.push_back(i);if(g.maxr>=goal-1)heavy.push_back(i);
  }
 }
 unsigned compress(U w)const{w=K.rem(w);unsigned z=0,p=0;for(int j=0;j<33;j++)if(!K.p[j])z|=((w>>j)&1)<<p++;return z;}
 bool pairtest(){
  for(size_t a=0;a<productive.size();a++)for(size_t b=a+1;b<productive.size();b++){
   int i=productive[a],j=productive[b];if(G[i].maxr+G[j].maxr<goal)continue;
   for(int x=0;x<8;x++)for(int y=0;y<8;y++){
    auto Q=G[i].B[x].D;auto V=G[j].B[y].D;if(Q.r+V.r<goal)continue;++np;
    Q.add(V);if(Q.r==goal){hit={{i,x},{j,y}};return true;}
   }
  }
  return false;
 }
 bool tritest(int i,int j,int k,unordered_set<U>&seen){
  if(G[i].maxr+G[j].maxr+G[k].maxr<goal-1)return false;
  array<int,3>I{i,j,k};sort(I.begin(),I.end());assert(I[0]!=I[1]&&I[1]!=I[2]&&I[2]<(1<<19));
  const U M=U(I[0])|(U(I[1])<<19)|(U(I[2])<<38);if(!seen.insert(M).second)return false;++seenTri;
  for(int x=0;x<8;x++)if(G[i].B[x].anchor>=0)for(int y=0;y<8;y++)if(G[j].B[y].anchor>=0){
   const int z=x^y;auto A=G[i].B[x],B=G[j].B[y],C=G[k].B[z];
   if(C.anchor<0||A.D.r+B.D.r+C.D.r<goal-1)continue;++nt;
   A.D.add(B.D);A.D.add(C.D);A.D.insert(A.q^B.q^C.q);
   if(A.D.r==goal){hit={{i,x},{j,y},{k,z}};return true;}
  }
  return false;
 }
 bool search(){
  if(pairtest())return true;unordered_set<U>seen;
  for(int i:heavy)for(int j=0;j<int(R.G.size());j++)if(i!=j){auto q=R.idx.find(R.G[i].key^R.G[j].key);if(q!=R.idx.end()&&tritest(i,j,q->second,seen))return true;}
  for(size_t a=0;a<productive.size();a++)for(size_t b=a+1;b<productive.size();b++){
   int i=productive[a],j=productive[b];auto q=R.idx.find(R.G[i].key^R.G[j].key);if(q!=R.idx.end()&&tritest(i,j,q->second,seen))return true;
  }
  return false;
 }
 void witness(){
  R80 E;array<pair<unsigned,unsigned>,32>AB{};array<unsigned,32>W{};
  auto ins=[&](unsigned a,unsigned b){const V v=dy(a,b);auto [r,z]=E.reduce(v);if(!r)return;assert(E.r<32);AB[E.r]={a,b};E.insert(v,1ull<<E.r);};
  for(U z:Kcoords){V w=R.lift(z);unsigned a=0,b=0;for(int i=0;i<8;i++)if(unsigned u=w>>(10*i)&1023){if(b)assert(b==u);b=u;a|=1u<<i;}assert(a&&b);ins(a,b);}
  assert(E.r==K.r);
  for(auto [i,l]:hit)for(int j=R.G[i].begin;j<R.G[i].end;j++){const auto&t=R.R[j];if(L[compress(t.z)]==unsigned(l))ins(t.a,t.b);}
  assert(E.r==32);
  for(int i=0;i<20;i++){auto[q,z]=E.reduce(R.J[i]);assert(!q);for(U u=z;u;u&=u-1)W[__builtin_ctzll(u)]|=1u<<i;}
  cout<<"EXACT_SUCCESS_TERMS 32\n";for(int i=0;i<32;i++){assert(W[i]);cout<<AB[i].first<<' '<<AB[i].second<<' '<<W[i]<<'\n';}
  for(int i=0;i<20;i++){V z=0;for(int t=0;t<32;t++)if(W[t]>>i&1)z^=dy(AB[t].first,AB[t].second);assert(z==R.J[i]);}
 }
};
int main(int argc,char**argv){
 ifstream T(argv[1]);int id;T>>id;array<array<unsigned,3>,33>S{};for(auto&f:S)assert(T>>f[0]>>f[1]>>f[2]);Raw R(S);
 ifstream I(argv[2]);int m,n,c;I>>n>>m>>c;assert(n==20);array<U,20>X{};for(auto&x:X)I>>x;vector<U>Z(m);for(auto&x:Z){unsigned y;I>>x>>y;}
 for(int j=0;j<20;j++)assert(R.lift(X[j])==R.J[j]);
 ifstream L(argv[3]);string w;unsigned f,g,h;U keep;int r,missing,j=0;
 while(L>>w){if(w!="HIT"){getline(L,w);continue;}L>>f>>g>>h>>keep>>r>>missing;assert(r+missing==30);if(r!=atoi(argv[4]))continue;
  Gate G(R,Z,keep,X);cout<<"H "<<j++<<" groups "<<R.G.size()<<" prod "<<G.productive.size()<<" heavy "<<G.heavy.size()<<endl;
  if(G.search()){G.witness();return 0;}
  cout<<"H_NEG pair "<<G.np<<" tri "<<G.nt<<" distinct "<<G.seenTri<<endl;
 }
 cout<<"SUMMARY "<<j<<" exact-negative H charts"<<endl;
}
