#define main restricted_quot_main_internal
#include "binary425_D134_restricted_flip_lift.cpp"
#undef main
#include <numeric>
struct Rsrc {array<int,3>d;vector<array<B,3>> T;};
B catalog_hash(const Alg&A){B y=0;for(auto t:A)y+=mix(B(t[0])+(B(t[1])<<8)+(B(t[2])<<28));return y;}
struct Plane{
 array<U,3> rows{};int k=0;
 vector<U> get()const{return vector<U>(rows.begin(),rows.begin()+k);}
};
void gens(int n,int k,int r,int prev,Plane A,vector<Plane>&O){
 if(r==k){
  U pivot=0;for(int j=0;j<k;j++)pivot|=A.rows[j];
  vector<array<int,2>> foot;for(int i=0;i<k;i++){int j=31-__builtin_clz(A.rows[i]);for(int p=0;p<j;p++)if(!((pivot>>p)&1))foot.push_back({i,p});}
  O.push_back(A);
  for(unsigned s=1;s<(1u<<foot.size());s++){auto[t,v]=foot[__builtin_ctz(s)];A.rows[t]^=U(1)<<v;O.push_back(A);}
  return;
 }
 for(int j=prev+1;j<n;j++){A.rows[r]=U(1)<<j;gens(n,k,r+1,j,A,O);}
}
bool inside(Plane P,U v){
 for(int i=P.k-1;i>=0;i--){int k=31-__builtin_clz(P.rows[i]);if((v>>k)&1)v^=P.rows[i];}
 return !v;
}
bool complement(Plane P,Plane Q){
 array<U,3>p{};int s=P.k;
 for(int i=0;i<s;i++){
  U w=0;for(int j=0;j<s;j++)w|=U(__builtin_parity(P.rows[i]&Q.rows[j]))<<j;
  while(w){int k=__builtin_ctz(w);if(!p[k]){p[k]=w;break;}w^=p[k];}
  if(!w)return false;
 }
 return true;
}
Alg project(const Rsrc&S,int h,Plane K,Plane G){
 int n=S.d[h],m=n-K.k;vector<U>B;
 array<U,8>pivot{};
 for(U x=1;x<(1u<<n);x++){
  bool ok=true;for(int j=0;j<K.k;j++)if(__builtin_parity(x&K.rows[j]))ok=false;
  if(!ok)continue;
  U y=x;while(y){int j=31-__builtin_clz(y);if(!pivot[j]){pivot[j]=y;B.push_back(x);break;}y^=pivot[j];}
 }
 assert(int(B.size())==m);
 for(int j=0;j<G.k;j++)B.push_back(G.rows[j]);
 assert(int(B.size())==n);
 vector<U>coords(1<<n);
 for(U a=1;a<(1u<<n);a++){
  U v=0;for(int b=0;b<n;b++)if((a>>b)&1)v^=B[b];
  assert(v&&coords[v]==0);coords[v]=a;
 }
 int i=(h+2)%3;int r=S.d[i],c=S.d[(h+1)%3];Alg A;
 for(auto raw:S.T){
  U x=0,y=0;
  for(int j=0;j<r;j++){
   U v=(raw[i]>>(j*n))&((1u<<n)-1);
   for(int k=0;k<m;k++)if(__builtin_parity(v&B[k]))x|=U(1)<<(j*m+k);
  }
  for(int j=0;j<c;j++){
   U v=0;for(int k=0;k<n;k++)v|=((raw[h]>>(k*c+j))&1)<<k;
   U z=coords[v]&((1u<<m)-1);while(z){int k=__builtin_ctz(z);z&=z-1;y|=U(1)<<(k*c+j);}
  }
  T t{U(raw[0]),U(raw[1]),U(raw[2])};t[i]=x;t[h]=y;if(x&&y)A.push_back(t);
 }
 return A;
}
