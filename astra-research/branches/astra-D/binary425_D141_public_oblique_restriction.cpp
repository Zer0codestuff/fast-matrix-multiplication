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
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n;cin>>n;vector<Rsrc>S(n);
 for(auto &X:S){int r;cin>>X.d[0]>>X.d[1]>>X.d[2]>>r;X.T.resize(r);for(auto&t:X.T)cin>>t[0]>>t[1]>>t[2];}
 assert(cin);array<int,3> dst{2,4,5};int lo=stoi(argv[1]),hi=stoi(argv[2]),target_raw=stoi(argv[3]),nsearch=stoi(argv[4]);mt19937 rng(14102026);
 vector<array<int,3>>Opt;unordered_set<B>seen,emit;
 for(int j=lo;j<min(hi,n);j++){
   const auto &s=S[j];int h=-1,q=0;for(int i=0;i<3;i++)if(s.d[i]>dst[i]){assert(h<0);h=i;q=s.d[i]-dst[i];}
   int r=s.T.size(),best=target_raw+1,scouts=0,neutral=0;uint64_t tests=0,cand=0;auto t0=chrono::steady_clock::now();
   auto emit_terms=[&](Alg A,int u,int v,int raw){
    tidy(A);if(A.size()<best)best=A.size();
    if(A.size()<=33&&emit.insert(catalog_hash(A)).second){
     cout<<(A.size()<=32?"SUCCESS ":"NEUTRAL ")<<j<<" "<<u<<" "<<v<<" "<<raw<<" "<<A.size()<<endl;
     for(auto t:A)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";++neutral;
     if(A.size()<=32)return true;
    }
    if(A.size()>34||!seen.insert(catalog_hash(A)).second||scouts>=nsearch)return false;
    ++scouts;const auto initial=A;
    for(int k=0;k<2000;k++){
      if(k%256==255)A=initial;
      if(!moves(A,Opt))break;
      flip(A,Opt[rng()%Opt.size()],rng()&1);
      if(A.size()<=33){
       if(emit.insert(catalog_hash(A)).second){
         cout<<(A.size()<=32?"SUCCESS ":"NEUTRAL ")<<j<<" "<<u<<" "<<v<<" "<<raw<<" "<<A.size()<<endl;
         for(auto t:A)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";++neutral;
         if(A.size()<=32)return true;
       }
       if(A.size()<initial.size())break;
      }
    }
    return false;
   };
   if(h<0){Alg T;for(auto x:s.T)T.push_back({U(x[0]),U(x[1]),U(x[2])});if(emit_terms(T,-1,-1,int(T.size())))return 0;}
   else{
     assert(q>=1&&q<=3&&r<64);
     vector<Plane> V;int N=s.d[h];Plane K{};K.k=q;gens(N,q,0,-1,K,V);int u=(h+2)%3;
     vector<pair<B,int>>A,C;
     for(unsigned k=0;k<V.size();k++){
       B i0=0,o0=0;for(int l=0;l<r;l++){
         const auto&t=s.T[l];bool hit=true;
         for(int j0=0;j0<s.d[u];j0++)if(!inside(V[k],(t[u]>>(j0*N))&((1u<<N)-1))){hit=false;break;}
         if(hit)i0|=B(1)<<l;
         hit=true;int c0=s.d[(h+1)%3];
         for(int j0=0;j0<c0;j0++){
          U x=0;for(int k0=0;k0<N;k0++)x|=((t[h]>>(k0*c0+j0))&1)<<k0;
          if(!inside(V[k],x)){hit=false;break;}
         }
         if(hit)o0|=B(1)<<l;
       }
       A.push_back({i0,int(k)});C.push_back({o0,int(k)});
     }
     auto cmp=[](auto a,auto b){return __builtin_popcountll(a.first)>__builtin_popcountll(b.first);};
     sort(A.begin(),A.end(),cmp);sort(C.begin(),C.end(),cmp);
     for(auto [in,i0]:A){
       int b=__builtin_popcountll(in);if(b+__builtin_popcountll(C[0].first)<r-target_raw)break;
       for(auto [out,o0]:C){
        if(b+__builtin_popcountll(out)<r-target_raw)break;
        int n=r-__builtin_popcountll(in|out);if(n>target_raw)continue;
        ++tests;if(!complement(V[i0],V[o0]))continue;
        ++cand;auto U0=project(s,h,V[i0],V[o0]);assert(int(U0.size())==n);
        if(emit_terms(U0,i0,o0,n))return 0;
       }
     }
   }
   cout<<"source "<<j<<" h "<<h<<" codim "<<q<<" tested_mask_pairs "<<tests<<" feasible_flags "<<cand<<" best_after_tidy "<<best<<" flip_seeds "<<scouts<<" neutral "<<neutral<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
}
