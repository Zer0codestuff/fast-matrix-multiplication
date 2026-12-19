#define main restricted_quot_main_internal
#include "binary425_D134_restricted_flip_lift.cpp"
#undef main
#include <map>
#include <set>
struct Fast {
 array<int,201> p;array<V,34> v;array<B,34> coords;int s=0;
 Fast(){p.fill(-1);}
 bool add(V x,B u,B &dep){for(int k;(k=x.hi())>=0;){int j=p[k];if(j<0){assert(s<34);p[k]=s;v[s]=x;coords[s]=u;++s;return true;}x.add(v[j]);u^=coords[j];}dep=u;return false;}
 bool solve(V x,B &u)const{for(int k;(k=x.hi())>=0;){int j=p[k];if(j<0)return false;x.add(v[j]);u^=coords[j];}return true;}
 V rem(V x)const{V y;for(int k;(k=x.hi())>=0;){int j=p[k];if(j<0){y.set(k);x.clear(k);}else x.add(v[j]);}return y;}
};
struct Extra {U a,b;B coeff;};
vector<Extra> catalog(const Alg&A,int i,int j,const Fast&S){
 set<B> old;for(auto t:A)old.insert(B(t[i])+(B(t[j])<<20));
 array<array<V,20>,10>R{};
 for(int u=0;u<D[i];u++)for(int v=0;v<D[j];v++){V E;E.set(u*D[j]+v);R[u][v]=S.rem(E);}
 vector<Extra> out;array<V,20>F{};
 U p=0;for(int h=1;h<(1<<D[i]);h++){
   int u=__builtin_ctz(unsigned(h));p^=U(1)<<u;Fast H;vector<B>ker;
   for(int v=0;v<D[j];v++){F[v].add(R[u][v]);B b=0;if(!H.add(F[v],1ull<<v,b))ker.push_back(b);}
   vector<B>K(1);for(B b:ker){int k=K.size();for(int j=0;j<k;j++)K.push_back(K[j]^b);}
   for(B b:K)if(b&&!old.count(B(p)+(b<<20))){
     B c=0;assert(S.solve(dy(p,U(b),D[j]),c));out.push_back({p,U(b),c});
   }
 }
 return out;
}
struct Type{U z,y;B ids;};
bool solve_component(const vector<Extra>&Ext,const vector<int>&IDs,const Alg&A,int h,B slots,int limit,vector<int>&choose,B&outids,vector<U>&answer,bool&capped,uint64_t&nodes){
 int n=IDs.size();if(n>limit){capped=true;return false;}
 vector<int>I;for(int i=0;i<33;i++)if((slots>>i)&1)I.push_back(i);
 int Z=I.size();
 for(U mask=1;mask<(1u<<n);mask++){
   int k=__builtin_popcount(mask);if(k>=Z)continue;
   vector<int>tmp; for(int b=0;b<n;b++)if((mask>>b)&1)tmp.push_back(IDs[b]);
   map<pair<U,U>,B> G;map<B,B> Rank;
   int rr=0,candidate_count=0;array<U,33> C{};
   for(int i:I){
      U z=0;for(int b=0;b<k;b++)if((Ext[tmp[b]].coeff>>i)&1)z|=1u<<b;
      C[i]=z;if(!z)continue;
      G[{z,A[i][h]}]|=B(1)<<i;++candidate_count;
      B x=(B(z)<<20)|A[i][h];
      while(x){int k1=63-__builtin_clzll(x);if(!Rank.count(k1)){Rank[k1]=x;rr++;break;}x^=Rank[k1];}
   }
   if(candidate_count<=k||rr==candidate_count)continue;
   vector<Type>S;map<U,int>max_by_z;for(auto [P,v]:G){S.push_back({P.first,P.second,v});int c=__builtin_popcountll(v);max_by_z[P.first]=max(max_by_z[P.first],c);}
   int max_rows=0;for(auto [z,c]:max_by_z)max_rows+=c;if(max_rows<=k)continue;
   sort(S.begin(),S.end(),[](const Type&a,const Type&b){return __builtin_popcountll(a.ids)>__builtin_popcountll(b.ids);});
   vector<int>suffix(S.size()+1);for(int i=int(S.size())-1;i>=0;i--)suffix[i]=suffix[i+1]+__builtin_popcountll(S[i].ids);
   array<pair<U,U>,20>P{};
   auto dfs=[&](auto&&self,int j,B O)->bool{
     if(++nodes>12000){capped=true;return false;}
     int b=__builtin_popcountll(O);
     if(b>k){
      choose=tmp;outids=O;answer.assign(k,0);
      for(int l=0;l<k;l++)if(P[l].first){
       U z=P[l].first^(1u<<l),y=P[l].second;while(z){int m=__builtin_ctz(z);z&=z-1;y^=answer[m];}
       answer[l]=y;
      }
      return true;
     }
     if(j>=int(S.size())||b+suffix[j]<=k)return false;
     for(int t=j;t<int(S.size());t++){
       U z=S[t].z,y=S[t].y;int at=-1;
       while(z){int u=31-__builtin_clz(z);if(!P[u].first){P[u]={z,y};at=u;break;}z^=P[u].first;y^=P[u].second;}
       if(!z&&y)continue;
       if(self(self,t+1,O|S[t].ids))return true;
       if(at>=0)P[at]={};
       if(capped)return false;
     }
     return false;
   };
   if(dfs(dfs,0,0))return true;
   if(capped)return false;
 }
 return false;
}
bool lower(const Alg&A,int h,Alg&O,int &num,bool&capped,uint64_t&nodes){
 int i=(h+1)%3,j=(h+2)%3;if(D[i]>D[j])swap(i,j);
 Fast S;vector<V>rows;for(int t=0;t<33;t++){V D0=dy(A[t][i],A[t][j],D[j]);rows.push_back(D0);B u=0;S.add(D0,B(1)<<t,u);}
 if(S.s<33){
   array<U,33>Z{};for(int w=0;w<D[h];w++){
      V y;for(int t=0;t<33;t++)if((A[t][h]>>w)&1)y.add(rows[t]);
      B r=0;assert(S.solve(y,r));while(r){int k=__builtin_ctzll(r);r&=r-1;Z[k]|=1u<<w;}
   }
   O.clear();for(int t=0;t<33;t++)if(Z[t]){T u=A[t];u[h]=Z[t];O.push_back(u);}return O.size()<33;
 }
 auto X=catalog(A,i,j,S);num=int(X.size());
 if(num==0)return false;
 if(num>64){capped=true;return false;}
 B todo=num==64?~B(0):(B(1)<<num)-1;
 while(todo){
   B C=0,rows=0,R=B(1)<<__builtin_ctzll(todo);
   while(R!=C){
     C=R;for(B u=R;u;u&=u-1)rows|=X[__builtin_ctzll(u)].coeff;
     for(B u=todo;u;u&=u-1){int k=__builtin_ctzll(u);if(X[k].coeff&rows)R|=B(1)<<k;}
   }
   todo^=C;vector<int>I;for(B u=C;u;u&=u-1)I.push_back(__builtin_ctzll(u));
   vector<int>D0;vector<U>V;B kill=0;
   bool c0=false;if(solve_component(X,I,A,h,rows,18,D0,kill,V,c0,nodes)){
      array<U,33>Y{};for(int k=0;k<33;k++)Y[k]=A[k][h];
      for(size_t j0=0;j0<D0.size();j0++)for(B u=X[D0[j0]].coeff;u;u&=u-1)Y[__builtin_ctzll(u)]^=V[j0];
      O.clear();for(int k=0;k<33;k++)if(Y[k]){T t=A[k];t[h]=Y[k];O.push_back(t);}
      for(size_t q=0;q<D0.size();q++)if(V[q]){T t{};auto a=X[D0[q]];t[h]=V[q];t[i]=a.a;t[j]=a.b;O.push_back(t);}
      assert(O.size()<33);return true;
   }
   capped|=c0;
 }
 return false;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==33);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]);long long caps=0,checked=0;uint64_t nodes=0;auto t0=chrono::steady_clock::now();
 for(int i=lo;i<min(n,hi);i++){
  for(int h=1;h<=1;h++){
   Alg O;int q=0;bool cap=false;uint64_t node=0;++checked;
   if(lower(S[i],h,O,q,cap,node)){
      cout<<"SUCCESS "<<i<<" "<<h<<" "<<O.size()<<" catalog "<<q<<" nodes "<<node<<endl;
      for(auto t:O)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";return 0;
   }
   if(cap)cout<<"CAP "<<i<<' '<<q<<' '<<node<<'\n'; caps+=cap;nodes+=node;
  }
  if(i%100==99)cout<<"progress "<<i<<" checked "<<checked<<" caps "<<caps<<" nodes "<<nodes<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"NO_WITNESS checked "<<checked<<" caps "<<caps<<" nodes "<<nodes<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
