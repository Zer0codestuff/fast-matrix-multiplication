struct Lbl{
 array<U,20>P{},F{};int r=0;
 bool add(U a,U v){
  while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],v^=F[j];else{P[j]=a;F[j]=v;++r;return true;}}
  return !v;
 }
 pair<U,U>solve(U a)const{U f=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,f};a^=P[j];f^=F[j];}return {0,f};}
 E ker()const{
  vector<pair<U,U>>X;for(U j=0;j<20;j++)if(P[j])X.push_back({P[j],F[j]});
  U i=0;
  for(U j=0;j<2;j++){
   U p=i;while(p<X.size()&&!(X[p].second>>j&1))++p;
   if(p==X.size())continue;swap(X[i],X[p]);
   for(U q=i+1;q<X.size();q++)if(X[q].second>>j&1)X[q].first^=X[i].first,X[q].second^=X[i].second;
   ++i;
  }
  E M;for(U j=i;j<X.size();j++)assert(!X[j].second),M.ins(X[j].first);
  assert(M.r==r-int(i));return M;
 }
};
struct Form{vector<U>f;E low;};
struct Pal {
 vector<Atom>X;array<vector<Form>,3>M;
 Pal(const T&a,const T&b,U off,U d){
  E C;for(U i=0;i<d;i++)C.ins(dy(a[off+i],b[off+i]),1u<<i);
  assert(C.r==int(d));E P;X=atoms(a,b,off,d,P);
  vector<U>V;
  for(auto[u,v]:X){auto[z,f]=C.solve(dy(u,v));assert(!z&&f);V.push_back(f);}
  for(U g=1;g<1u<<d;g++)for(U h=0;h<1u<<d;h++)if(g!=h){
   Form F;for(U j=0;j<V.size();j++){
    U f=__builtin_parity(g&V[j])|(__builtin_parity(h&V[j])<<1);F.f.push_back(f);
    if(!f)F.low.ins(dy(X[j][0],X[j][1]));
   }
   const U r=h?2:1;
   if(F.low.r==int(d-r))M[r].push_back(F);
  }
 }
};
Atom factor(U x){
 U a=0,b=0;for(U j=0;j<4;j++)if(U y=x>>(5*j)&31){a|=1u<<j;if(!b)b=y;else assert(b==y);}
 assert(a&&b);return {a,b};
}
struct Edge{U unknown,trace;};
array<vector<Edge>,2> link(const vector<Atom>&X,const Form&F,U f){
 array<vector<Edge>,2>R;array<array<bool,512>,2>seen{};
 for(U i=0;i<X.size();i++)if(F.f[i]==f){
  auto[a,b]=X[i];const U x=dy(a,b);
  for(U v=1;v<32;v++)if(v!=b&&!seen[0][(a<<5)|v]){
   seen[0][(a<<5)|v]=true;U y=dy(a,v);R[0].push_back({y,x^y});
  }
  for(U u=1;u<16;u++)if(u!=a&&!seen[1][(u<<5)|b]){
   seen[1][(u<<5)|b]=true;U y=dy(u,b);R[1].push_back({y,x^y});
  }
 }
 return R;
}
U knownlink(const Pal&X,const Form&A,U p,const Pal&Y,const Form&B,U q){
 U am=0;bool bm=false;
 for(U i=0;i<X.X.size();i++)if(A.f[i]==p)for(U j=0;j<Y.X.size();j++)if(B.f[j]==q){
  auto[a,b]=X.X[i];auto[u,v]=Y.X[j];if(a==u&&b!=v)am=dy(a,b)^dy(u,v);
  if(b==v&&a!=u)bm=true;
 }
 return bm?am:0;
}
