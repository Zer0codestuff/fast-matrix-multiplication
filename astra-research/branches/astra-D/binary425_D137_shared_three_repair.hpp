struct VV {
 V x{},y{};
 int hi()const{int k=y.hi();return k<0?x.hi():200+k;}
 void add(const VV&b){x.add(b.x);y.add(b.y);}
};
struct EE {
 array<int,401>L;vector<VV>Q;vector<U>B;
 EE(){L.fill(-1);Q.reserve(20);B.reserve(20);}
 void add(VV x,U u){for(int k;(k=x.hi())>=0;){int p=L[k];if(p<0){L[k]=Q.size();Q.push_back(x);B.push_back(u);return;}x.add(Q[p]);u^=B[p];}}
 bool solve(VV x,U&u){for(int k;(k=x.hi())>=0;){int p=L[k];if(p<0)return false;x.add(Q[p]);u^=B[p];}return true;}
};
bool shared_three(const Alg&A,const Multi&Q,Alg&O,int cap,unsigned seed){
 if(A.size()!=29||Q.g.size()!=2)return false;
 E B;int n=A.size(),d=D[Q.i],m=D[Q.j];
 for(int k=0;k<n;k++)B.add(dy(A[k][Q.i],A[k][Q.j],m),uint64_t(1)<<k);
 V R0=B.rem(Q.miss[0]),R1=B.rem(Q.miss[1]);
 if(R0.hi()<0||R1.hi()<0||(R0^R1).hi()<0)return false;
 vector<U>V0;for(auto u:A)V0.push_back(u[Q.i]);
 for(int i=0;i<d;i++)V0.push_back(U(1)<<i);
 sort(V0.begin(),V0.end());V0.erase(unique(V0.begin(),V0.end()),V0.end());
 mt19937 gen(seed);
 if(int(V0.size())<cap){
  set<U>S(V0.begin(),V0.end());while(int(V0.size())<min(cap,(1<<d)-1)){
    U x=(gen()%((1<<d)-1))+1;if(S.insert(x).second)V0.push_back(x);
  }
 }
 if(int(V0.size())>cap){shuffle(V0.begin(),V0.end(),gen);V0.resize(cap);}
 vector<array<V,20>> Tbl(V0.size());vector<E>Bas(V0.size());
 vector<V>Q0(V0.size()),Q1(V0.size());
 for(size_t a=0;a<V0.size();a++){
  for(int j=0;j<m;j++){Tbl[a][j]=B.rem(dy(V0[a],U(1)<<j,m));Bas[a].add(Tbl[a][j],uint64_t(1)<<j);}
  Q0[a]=Bas[a].rem(R0);Q1[a]=Bas[a].rem(R1);
 }
 vector<vector<array<V,20>>> Rem(V0.size(),vector<array<V,20>>(V0.size()));
 for(size_t u=0;u<V0.size();u++)for(size_t v=0;v<V0.size();v++)for(int j=0;j<m;j++)Rem[u][v][j]=Bas[u].rem(Tbl[v][j]);
 for(size_t a=0;a<V0.size();a++)for(size_t b=0;b<V0.size();b++)for(size_t c=0;c<V0.size();c++){
  EE L;for(int j=0;j<m;j++)L.add({Rem[a][c][j],Rem[b][c][j]},U(1)<<j);
  U z=0;if(!L.solve({Q0[a],Q1[b]},z))continue;
  V Z=B.rem(dy(V0[c],z,m));
  uint64_t x=0,y=0;
  assert(Bas[a].solve(R0^Z,x));assert(Bas[b].solve(R1^Z,y));
  auto D0=dy(V0[a],U(x),m),D1=dy(V0[b],U(y),m),D2=dy(V0[c],z,m);
  uint64_t f=0,g=0;
  assert(B.solve(Q.miss[0]^D0^D2,f));assert(B.solve(Q.miss[1]^D1^D2,g));
  O=A;
  for(int i=0;i<n;i++){if((f>>i)&1)O[i][Q.h]^=Q.g[0];if((g>>i)&1)O[i][Q.h]^=Q.g[1];}
  if(x){T t{};t[Q.i]=V0[a];t[Q.j]=U(x);t[Q.h]=Q.g[0];O.push_back(t);}
  if(y){T t{};t[Q.i]=V0[b];t[Q.j]=U(y);t[Q.h]=Q.g[1];O.push_back(t);}
  if(z){T t{};t[Q.i]=V0[c];t[Q.j]=z;t[Q.h]=Q.g[0]^Q.g[1];O.push_back(t);}
  return true;
 }
 return false;
}
