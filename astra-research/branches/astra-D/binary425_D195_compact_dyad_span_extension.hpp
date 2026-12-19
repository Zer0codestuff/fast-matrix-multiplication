struct CatalogGroup {
 V coset,base;E core;vector<T> W;
};
vector<U> subspace(const E& X){
 vector<U>Z{0};for(V q:X.Q){int n=Z.size();for(int i=0;i<n;i++)Z.push_back(Z[i]^U(q.a[0]));}
 return Z;
}
bool build_patch(const vector<T>&W,const vector<V>&C,int h,int i,int j,int k,Alg&K) {
 E S;K.clear();
 for(auto t:W){V z=dy(t[i],t[j],D[j]);B q=0;if(!S.solve(z,q)){S.add(z,1ull<<K.size());K.push_back(t);}}
 if(int(K.size())>k)return false;
 array<U,10>Z{};
 for(int u=0;u<D[h];u++){
   B facts=0;if(!S.solve(C[u],facts))return false;
   for(B v=facts;v;v&=v-1)K[low(v)][h]|=1u<<u;
 }
 Alg O;for(auto t:K)if(t[h])O.push_back(t);K=O;return true;
}
bool compact_extension(const Alg&S,int k,int h,int r,Alg&O){
 const int i=(h+1)%3,j=(h+2)%3;vector<V>C(D[h]);E X,AX,BX;
 for(auto t:S){V a=dy(t[i],t[j],D[j]);for(U u=t[h];u;u&=u-1)C[low(u)].add(a);}
 for(auto d:C)X.add(d);
 assert(int(X.Q.size())==r);
 for(auto d:X.Q){
   for(int a=0;a<D[i];a++){V v;for(int b=0;b<D[j];b++)if(d.test(a*D[j]+b))v.set(b);BX.add(v);}
   for(int b=0;b<D[j];b++){V v;for(int a=0;a<D[i];a++)if(d.test(a*D[j]+b))v.set(a);AX.add(v);}
 }
 auto PP=subspace(AX),QQ=subspace(BX);
 vector<T> W;vector<CatalogGroup>G;unordered_map<array<B,4>,int,Hash> Id;E inside;
 for(U a:PP)if(a)for(U b:QQ)if(b){
   T t{};t[i]=a;t[j]=b;
   V y=dy(a,b,D[j]),z=X.rem(y);
   if(z.hi()<0){inside.add(y);W.push_back(t);continue;}
   if(!Id.count(z.a)){Id[z.a]=G.size();G.emplace_back();G.back().coset=z;G.back().base=y;}
   auto& g=G[Id[z.a]];g.W.push_back(t);g.core.add(y^g.base);
 }
 auto check=[&](const vector<int>& group)->bool {
   vector<T>K=W;for(int i:group)K.insert(K.end(),G[i].W.begin(),G[i].W.end());
   return build_patch(K,C,h,i,j,k,O);
 };
 if(int(inside.Q.size())==r)return check({});
 if(k==r)return false;
 for(int u=0;u<int(G.size());u++){
   E P=inside;for(V z:G[u].core.Q)P.add(z);
   if(int(P.Q.size())==r){assert(check({u}));return true;}
 }
 if(k==r+1)return false;
 assert(k==r+2);
 for(int u=0;u<int(G.size());u++)for(int v=u+1;v<int(G.size());v++){
    auto U0=G[u].coset^G[v].coset;auto z=Id.find(U0.a);int w=z==Id.end()?-1:z->second;
    if(w>=0&&w<v)continue;
    int hi=inside.Q.size()+G[u].core.Q.size()+G[v].core.Q.size()+(w>=0?G[w].core.Q.size()+1:0);
    if(hi<r)continue;
    E H=inside;for(auto y:G[u].core.Q)H.add(y);for(auto y:G[v].core.Q)H.add(y);
    vector<int>R{u,v};
    if(w>=0){R.push_back(w);for(auto y:G[w].core.Q)H.add(y);H.add(G[u].base^G[v].base^G[w].base);}
    if(int(H.Q.size())==r){assert(check(R));return true;}
 }
 return false;
}
