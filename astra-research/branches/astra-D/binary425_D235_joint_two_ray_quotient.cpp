#define D232_LIBRARY
#include "binary425_D232_all_three_legs_oblique_rank_screen.cpp"
using Big=__uint128_t;
struct WV {
 array<B,7>D{};
 void put(int i){D[i/64]|=1ull<<(i%64);}
 int hi()const{for(int j=6;j>=0;j--)if(D[j])return 64*j+63-__builtin_clzll(D[j]);return -1;}
 void add(WV x){for(int k=0;k<7;k++)D[k]^=x.D[k];}
};
struct WE {
 array<int,401> p;vector<WV> R;vector<Big> C;
 WE(){p.fill(-1);}
 void insert(WV w,Big c){
   for(int k;(k=w.hi())>=0;){if(p[k]<0){p[k]=R.size();R.push_back(w);C.push_back(c);return;}int j=p[k];w.add(R[j]);c^=C[j];}
 }
 bool solve(WV x,Big &c)const{
   for(int k;(k=x.hi())>=0;){if(p[k]<0)return false;int j=p[k];x.add(R[j]);c^=C[j];}
   return true;
 }
};
vector<U> event_rays(const Alg&T,int h){
 int i=(h+1)%3,j=(h+2)%3;vector<U>R;unordered_set<U>store;
 for(int a=0;a<int(T.size());a++){
   store.insert(T[a][h]);for(int b=0;b<a;b++)if(T[a][i]==T[b][i]||T[a][j]==T[b][j]){
     U x=T[a][h]^T[b][h];if(x)store.insert(x);
   }
 }
 R.assign(store.begin(),store.end());sort(R.begin(),R.end());return R;
}
uint64_t scalar_out=0,joint_empty=0,joint_calls=0,joint_lo=0;
array<map<int,uint64_t>,3> summary;
bool attempt(const Alg&T,int h,U x,U y,Alg&O){
 const int p=low(x),q=low(y);assert(p!=q&&!(y>>p&1));if(x>>q&1)x^=y;
 Alg A=T;for(auto&t:A){if(t[h]>>p&1)t[h]^=x;if(t[h]>>q&1)t[h]^=y;}tidy(A);
 int n=A.size(),cap=32-n;if(cap<0)return false;
 ++summary[h][n];if(cap>2){++joint_lo;return false;}
 int i=(h+1)%3,j=(h+2)%3;if(D[i]>D[j])swap(i,j);
 int ell=D[i],s=D[j],d=ell*s;
 V M[2]{target(h,p,i,j),target(h,q,i,j)};
 E base;for(int a=0;a<n;a++)base.add(dy(A[a][i],A[a][j],s),1ull<<a);
 B coeff[2]{};
 const bool alone=base.solve(M[0],coeff[0])&&base.solve(M[1],coeff[1]);
 if(alone){
   O=A;
   for(int a=0;a<n;a++){if(coeff[0]>>a&1)O[a][h]^=x;if(coeff[1]>>a&1)O[a][h]^=y;}
   assert(replay(O));return true;
 }
 if(!cap)return false;
 array<vector<U>,2> mx;for(auto &u:mx)u.resize(1u<<ell);
 for(int k=0;k<2;k++){
   for(int a=0;a<ell;a++)for(int b=0;b<s;b++)mx[k][1u<<a]|=U(M[k].test(a*s+b))<<b;
   for(U u=1;u<(1u<<ell);u++){const U del=u&(-u);if(del!=u)mx[k][u]=mx[k][del]^mx[k][u^del];}
 }
 F bad{};
 for(U u=1;u<(1u<<ell);u++){
   if(!mx[0][u]&&!mx[1][u])continue;
   U V0[20]{};
   for(auto t:A)if(__builtin_parity(t[i]&u)){
     for(U x=t[j];x;){int k=31-__builtin_clz(x);if(V0[k])x^=V0[k];else{V0[k]=x;break;}}
   }
   for(int k=0;k<2;k++)for(U b=mx[k][u];b;){int j=31-__builtin_clz(b);if(!V0[j]){bad[u/64]|=1ull<<(u%64);break;}b^=V0[j];}
 }
 const auto &cs=X[ell][cap];const int nblocks=(1<<ell)/64;
 WV full;
 for(int k=0;k<2;k++)for(int q=0;q<d;q++)if(M[k].test(q))full.put(k*d+q);
 const V rem[2]{base.rem(M[0]),base.rem(M[1])};
 WV rhs;for(int k=0;k<2;k++)for(int q=0;q<d;q++)if(rem[k].test(q))rhs.put(k*d+q);
 bool entered=false;
 for(auto&C:cs){
   bool fail=false;for(int q=0;q<nblocks;q++)if(C.mask[q]&bad[q]){fail=true;break;}
   if(fail)continue;
   entered=true;
   // Faster joint linear test: two shared-kernel slices must both project
   // into the same known old dyad span on the surviving quotient.
   auto f=[&](U x){U z=0;for(int k=0;k<int(C.u.size());k++)z|=U(__builtin_parity(x&C.u[k]))<<k;return z;};
   E E1;for(auto t:A)E1.add(dy(f(t[i]),t[j],s));
   for(int k=0;k<2;k++){
      V R;for(int a=0;a<int(C.u.size());a++)R.add(dy(1u<<a,mx[k][C.u[a]],s));
      B v=0;if(!E1.solve(R,v)){fail=true;break;}
   }
   if(fail)continue;
   // Enumerate all (not necessarily distinct) A dyad rays in this plane,
   // and their nonzero binary mixtures across the two deleted slices.
   vector<U> in;
   for(U a=1;a<(1u<<ell);a++)if(!f(a))in.push_back(a);
   assert(in.size()==(1u<<cap)-1);
   vector<pair<U,U>> L;for(U a:in)for(U z=1;z<=3;z++)L.emplace_back(a,z);
   for(int a=0;a<int(L.size());a++)for(int b=a;b<(cap==1?a+1:int(L.size()));b++){
     ++joint_calls;
     WE E2;
     for(int k=0;k<cap;k++){
       auto [u,z]=L[k?b:a];
       for(int w=0;w<s;w++){
         auto R=base.rem(dy(u,1u<<w,s));WV H;
         for(int l=0;l<2;l++)if(z>>l&1)for(int gl=R.hi();gl>=0;gl=R.hi()){
            H.put(d*l+gl);R.clear(gl);
            if(l==0&&(z==3))H.put(d+gl);
         }
         E2.insert(H,Big(1)<<(k*s+w));
       }
     }
     Big z=0;if(!E2.solve(rhs,z))continue;
     O=A;
     V Z[2]{M[0],M[1]};
     for(int k=0;k<cap;k++){
       auto [u,bc]=L[k?b:a];U w=U(z>>(k*s))&((1u<<s)-1);
       if(w){array<U,3>t{};t[i]=u;t[j]=w;t[h]=(bc&1?x:0)^(bc&2?y:0);O.push_back(t);}
       for(int l=0;l<2;l++)if(bc>>l&1)Z[l].add(dy(u,w,s));
     }
     for(int l=0;l<2;l++){
       B u=0;assert(base.solve(Z[l],u));for(B s=u;s;s&=s-1)O[low(s)][h]^=(l==0?x:y);
     }
     assert(O.size()<=32&&replay(O));return true;
   }
 }
 ++scalar_out;if(!entered)++joint_empty;
 return false;
}
#ifndef D235_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int lo=stoi(argv[1]),hi=stoi(argv[2]),mode=stoi(argv[3]),emit=stoi(argv[4]);
 for(int a:{8,10})for(int b=1;b<=2;b++)make(a,b);
 int id=0,read=0;uint64_t planes=0,tries=0;string l,q;
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   istringstream L0(l);int seed,a,b,c,r;L0>>q>>seed>>a>>b>>c>>r;assert(r==33);
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   int i=id++;if(i<lo)continue;if(i>=hi)break;
   ++read;assert(replay(T));
   for(int h=0;h<3;h++)if(mode>>h&1){
     set<pair<U,U>> done;
     for(U x:event_rays(T,h)){
       Alg R=Quot(T,h,x).shrink(T);tidy(R);if(R.size()>32)continue;
       auto B0=event_rays(R,h);
       for(U y:B0){
         assert(!(y>>low(x)&1));
         pair<U,U> key{min(x,y),max(x,y)};if((x^y)<key.first)key={x^y,key.first};else if((x^y)<key.second)key.second=x^y;
         if(!done.insert(key).second)continue;
         ++planes;
         Alg O;
         if(attempt(T,h,x,y,O)){
           cout<<"SUCCESS "<<i<<" axis "<<h<<" rays "<<x<<' '<<y<<" rank "<<O.size()<<endl;
           for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
           return 0;
         }
       }
     }
   }
   if((i+1)%emit==0){cout<<"progress "<<i+1<<" planes "<<planes<<" screened "<<scalar_out<<" empty "<<joint_empty<<" joint_calls "<<joint_calls<<" below30 "<<joint_lo<<endl;}
 }
 cout<<"SUMMARY inputs "<<read<<" planes "<<planes<<" screened "<<scalar_out<<" empty "<<joint_empty<<" joint_calls "<<joint_calls<<" below30 "<<joint_lo<<endl;
 for(int h=0;h<3;h++)for(auto [k,v]:summary[h])cout<<h<<' '<<k<<' '<<v<<'\n';
}

#endif
