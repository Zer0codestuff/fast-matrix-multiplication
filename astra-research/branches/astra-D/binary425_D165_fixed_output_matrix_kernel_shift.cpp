#define D161_LIBRARY
#include "binary425_D161_near_residual_pairspan_recovery.cpp"
struct Hash {size_t operator()(const array<B,4>&a)const {B x=0;for(auto u:a)x=mix(x^u);return x;}};
bool matrix_factors(const V&A,int d,int n,U&u,U&v){
 u=v=0;
 for(int i=0;i<d;i++){
  U row=0;int b=i*n;
  for(int j=0;j<n;j++)if(A.test(b+j))row|=U(1)<<j;
  if(!row)continue;
  if(v&&v!=row)return false;
  v=row;u|=U(1)<<i;
 }
 return true;
}
pair<vector<U>,vector<U>> matrix_rank_components(const V&P,int d,int n){
 vector<U>V0,U0;array<U,20>E0{},C0{};
 for(int i=0;i<d;i++){
  U x=0;for(int j=0;j<n;j++)if(P.test(i*n+j))x|=U(1)<<j;
  U y=0;
  while(x){int k=31-__builtin_clz(x);if(E0[k]){x^=E0[k];y^=C0[k];}
  else {if(V0.size()==2)return {{1,1,1},{1,1,1}};
        E0[k]=x;C0[k]=U(1)<<V0.size();V0.push_back(x);U0.push_back(0);y^=C0[k];break;}}
  for(U a=y;a;a&=a-1)U0[low(a)]|=U(1)<<i;
 }
 return {U0,V0};
}
bool matches(const V&A,const V&B0){return A.a==B0.a;}
struct Shift {
 int h,i,j;
 Alg T;V err;U sig=0;
 array<V,32> dd,de;
 array<bool,32> se;
 uint64_t probes=0,passed=0,cap=0;
 unordered_set<array<B,4>,Hash> memo;
 Shift(Alg A,int a):h(a),i((h+1)%3),j((h+2)%3),T(move(A)){
   if(D[i]>D[j])swap(i,j);
   auto E0=standard(h,i,j);
   for(int t=0;t<32;t++){
      dd[t]=dy(T[t][i],T[t][j],D[j]);
      for(U u=T[t][h];u;u&=u-1)E0[low(u)].add(dd[t]);
   }
   for(int k=0;k<D[h];k++)if(E0[k].hi()>=0){
      if(sig&&!matches(err,E0[k])){sig=0;return;}
      if(!sig)err=E0[k];
      sig|=U(1)<<k;
   }
   U p,q;if(!sig)return;
   E span;for(auto t:T){V W;W.a[0]=t[h];span.add(W);}
   V w;w.a[0]=sig;B dummy=0;if(!span.solve(w,dummy)){sig=0;return;}
   for(int t=0;t<32;t++){de[t]=dd[t]^err;se[t]=matrix_factors(de[t],D[i],D[j],p,q);}
 }
 bool candidate(V M,Alg&O){
   if(!memo.insert(M.a).second)return false;
   ++probes;
   vector<int>non_affine;array<int,32>masks{};E G;
   B base=0;V residual;residual.a[0]=sig;
   auto vec=[&](int t,int z){V A;B w=T[t][h];A.a[0]=(z&1?w:0)^((z&2?w:0)<<D[h]);return A;};
   for(int t=0;t<32;t++){
      int f=1+2*se[t];U a,b;
      if(matrix_factors(dd[t]^M,D[i],D[j],a,b))f|=4;
      if(matrix_factors(de[t]^M,D[i],D[j],a,b))f|=8;
      masks[t]=f;
      if(wt(f)==3){non_affine.push_back(t);continue;}
      int x=low(f);base^=B(x)<<(2*t);residual.add(vec(t,x));
      if(wt(f)==4){for(int k=0;k<2;k++)G.add(vec(t,1<<k),B(1)<<(2*t+k));}
      else if(wt(f)==2){int y=low(f^(1<<x));G.add(vec(t,x^y),B(x^y)<<(2*t));}
   }
   vector<E>suffix(non_affine.size()+1,G);
   for(int p=int(non_affine.size())-1;p>=0;p--){
      suffix[p]=suffix[p+1];
      int t=non_affine[p];int f=masks[t];int a=low(f);residual.add(vec(t,a));base^=B(a)<<(2*t);
      for(U q=f^(1<<a);q;q&=q-1)suffix[p].add(vec(t,a^low(q)));
   }
   B z=0;
   if(!suffix[0].solve(residual,z))return false;
   ++passed;B answer=0;uint64_t nodes=0;
   auto dfs=[&](auto&&self,int p,V y,B bg)->bool{
      if(++nodes>15000){++cap;return false;}
      if(p==int(non_affine.size())){B z=0;if(!G.solve(y,z))return false;answer=bg^z;return true;}
      int t=non_affine[p],f=masks[t],a=low(f);
      for(U q=f;q;q&=q-1){
         int b=low(q);V u=y^vec(t,a^b);B z=0;if(!suffix[p+1].solve(u,z))continue;
         if(self(self,p+1,u,bg^(B(a^b)<<(2*t))))return true;
         if(nodes>15000)return false;
      }
      return false;
   };
   if(!dfs(dfs,0,residual,base))return false;
   O.clear();
   for(int t=0;t<32;t++){
      int z=(answer>>(2*t))&3;assert((masks[t]>>z)&1);
      V X=dd[t];if(z&1)X.add(err);if(z&2)X.add(M);
      T0(T[t],X,O);
   }
   assert(replay(O));return true;
 }
 void T0(::T t,V X,Alg&O){assert(matrix_factors(X,D[i],D[j],t[i],t[j]));if(t[i]&&t[j]&&t[h])O.push_back(t);}
 // Exact finite compression of one shared-left (or shared-right) affine family.
 // All v outside the at most 2*64 exceptional values give identical slot labels.
 bool stripe(const V& X,U u,bool tr,Alg& O){
   const int rows=tr?D[j]:D[i],cols=tr?D[i]:D[j],v0=low(u);
   set<U> special;
   for(int t=0;t<32;t++)for(int s=0;s<2;s++){
      V X0=X^(s?de[t]:dd[t]);
      auto row=[&](int a){U Q=0;for(int b=0;b<cols;b++)if(X0.test(tr?b*rows+a:a*cols+b))Q|=U(1)<<b;return Q;};
      U x=row(v0),q=0;bool outside=false;
      for(int a=0;a<rows;a++)if(a!=v0){
        U y=row(a)^(((u>>a)&1)?x:0);
        if(y){if(q&&q!=y){outside=true;break;}q=y;}
      }
      if(q&&!outside){special.insert(x);special.insert(x^q);}
   }
   for(U q:special){V R=tr?dy(q,u,D[j]):dy(u,q,D[j]);if(candidate(X^R,O))return true;}
   U z=0;while(special.contains(z))z++;
   assert(z<(1u<<cols));V R=tr?dy(z,u,D[j]):dy(u,z,D[j]);
   return candidate(X^R,O);
 }
 bool search(Alg&O,bool simple){
   assert(sig);if(candidate(V{},O))return true;
   for(int t=0;t<32;t++)if(candidate(dd[t],O)||candidate(de[t],O))return true;
   for(int a=0;a<32;a++)for(int b=a+1;b<32;b++)for(int p=0;p<2;p++)for(int q=0;q<2;q++){
      V X=p?de[a]:dd[a],Y=q?de[b]:dd[b],U0=X^Y;
      auto [A,B0]=matrix_rank_components(U0,D[i],D[j]);
      if(A.empty()||A.size()>2)continue;
      if(A.size()==2){
         for(int s=1;s<=3;s++)for(int z=1;z<=3;z++){
            U u=(s&1?A[0]:0)^(s&2?A[1]:0),v=(z&1?B0[0]:0)^(z&2?B0[1]:0);
            V R=dy(u,v,D[j]);U c,d;if(matrix_factors(U0^R,D[i],D[j],c,d)&&candidate(X^R,O))return true;
         }
      }else if(simple){
         if(stripe(X,A[0],false,O)||stripe(X,B0[0],true,O))return true;
      }
   }
   return false;
 }
};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),mode=stoi(argv[3]);
 for(int a=lo;a<hi;a++)for(int h=0;h<3;h++){
   if(mode==2&&h!=2)continue;
   Shift V(S[a],h);if(!V.sig)continue;
   Alg O;bool pass=V.search(O,mode>=1);
   cout<<(pass?"SUCCESS ":"checked ")<<a<<' '<<h<<" output "<<O.size()<<" probes "<<V.probes<<" relaxed "<<V.passed<<" caps "<<V.cap<<endl;
   if(pass){for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;}
 }
}
