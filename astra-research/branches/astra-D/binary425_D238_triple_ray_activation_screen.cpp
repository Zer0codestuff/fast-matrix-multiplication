#define D237_LIBRARY
#include "binary425_D237_joint_lower_rank_flag_screen.cpp"

struct WV3 {
 array<B,10>D{};
 void put(int i){D[i/64]|=1ull<<(i%64);}
 int hi()const{for(int j=9;j>=0;j--)if(D[j])return 64*j+63-__builtin_clzll(D[j]);return -1;}
 void add(const WV3&x){for(int k=0;k<10;k++)D[k]^=x.D[k];}
};
struct WE3 {
 array<int,601>p;vector<WV3>R;vector<Big>C;
 WE3(){p.fill(-1);}
 void insert(WV3 w,Big c){
   for(int k;(k=w.hi())>=0;){if(p[k]<0){p[k]=R.size();R.push_back(w);C.push_back(c);return;}int j=p[k];w.add(R[j]);c^=C[j];}
 }
 bool solve(WV3 x,Big &c)const{
   for(int k;(k=x.hi())>=0;){if(p[k]<0)return false;int j=p[k];x.add(R[j]);c^=C[j];}
   return true;
 }
};

using K3=array<U,3>;
K3 rref(K3 Z){
 sort(Z.begin(),Z.end(),[](U a,U b){return low(a)<low(b);});
 for(int j=2;j>0;j--)for(int i=0;i<j;i++)if(Z[i]>>low(Z[j])&1)Z[i]^=Z[j];
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)assert(((Z[i]>>low(Z[j]))&1)==(i==j));
 return Z;
}

struct Chart3 {
 Alg A;int h,p,s,ell,width,d,n,cap;K3 K;
 V M[8]{};V rem[8]{};E base;
 vector<U> m[8];Good G[8];int need[8]{};
 Chart3(Alg A0,int h0,K3 K0,int budget):A(A0),h(h0),p((h+1)%3),s((h+2)%3),n(A.size()),cap(budget-n),K(K0){
   if(D[p]>D[s])swap(p,s);ell=D[p];width=D[s];d=ell*width;
   for(int j=0;j<3;j++)M[1<<j]=target(h,low(K[j]),p,s);
   for(U q=1;q<8;q++){U lo=q&(-q);if(lo!=q)M[q]=M[lo]^M[q^lo];}
   for(int a=0;a<n;a++)base.add(dy(A[a][p],A[a][s],width),1ull<<a);
   for(int q=1;q<8;q++)rem[q]=base.rem(M[q]);
 }
};

uint64_t total3=0,lower3=0,mix3=0,ambient3=0,projection3=0,exact3=0,above3=0,seen3=0,pass3=0,boom3=0;
array<map<int,uint64_t>,3> typ3;
bool search3(Chart3&X,Alg&O){
 const int ell=X.ell,d=X.d,w=X.width,cap=X.cap,h=X.h,p=X.p,s=X.s;
 auto& A=X.A;auto& base=X.base;auto&C=X.K;
 ++total3;
 if(X.rem[1].hi()<0&&X.rem[2].hi()<0&&X.rem[4].hi()<0){
   O=A;
   for(int k=0;k<3;k++){
     B y=0;assert(base.solve(X.M[1<<k],y));
     for(B u=y;u;u&=u-1)O[low(u)][h]^=C[k];
   }
   assert(replay(O));return true;
 }
 if(!cap){++lower3;return false;}
 if(cap>6){++above3;return false;}
 for(int k:{1,2,4}){
   auto&M=X.m[k];M.resize(1u<<ell);
   for(int a=0;a<ell;a++)for(int b=0;b<w;b++)M[1u<<a]|=U(X.M[k].test(a*w+b))<<b;
   for(U u=1;u<(1u<<ell);u++){const U lo=u&(-u);if(lo!=u)M[u]=M[lo]^M[u^lo];}
 }
 for(U k=1;k<8;k++){const U lo=k&(-k);if(k!=lo){
   X.m[k].resize(1u<<ell);
   for(U u=0;u<(1u<<ell);u++)X.m[k][u]=X.m[lo][u]^X.m[k^lo][u];
 }}
 for(U u=0;u<(1u<<ell);u++){
   U V[20]{};
   if(X.m[1][u]||X.m[2][u]||X.m[4][u]) for(auto t:A)if(__builtin_parity(t[p]&u)){
     for(U x=t[s];x;){int k=31-__builtin_clz(x);if(V[k])x^=V[k];else{V[k]=x;break;}}
   }
   for(int k=1;k<8;k++){
     U b=X.m[k][u];while(b){int j=31-__builtin_clz(b);if(!V[j])break;b^=V[j];}
     if(!b)X.G[k].put(u);
   }
 }
 int wt=0;
 vector<pair<int,int>> Q;for(int k=1;k<8;k++)Q.emplace_back(X.G[k].size(),k);sort(Q.begin(),Q.end());
 for(auto [unused,k]:Q){
   for(;X.need[k]<=cap;X.need[k]++)
    if(flags(X.G[k],ell,ell-X.need[k],[](const vector<U>&){return true;}))break;
   if(X.need[k]>cap||(wt+=X.need[k])>4*cap){++lower3;return false;}
 }
 vector<array<int,8>> mixtures;array<int,8> counts{},act{};
 function<void(int,int)> count=[&](int k,int left){
   if(k==8){
     if(!left){for(int z=1;z<8;z++)if(act[z]<X.need[z])return;mixtures.push_back(counts);}
     return;
   }
   for(int j=0;j<=left;j++){
     counts[k]=j;for(int z=1;z<8;z++)if(__builtin_parity(k&z))act[z]+=j;
     count(k+1,left-j);
     for(int z=1;z<8;z++)if(__builtin_parity(k&z))act[z]-=j;
   }
 };
 count(1,cap);if(mixtures.empty()){++mix3;return false;}
 Good All=X.G[1];for(int k=2;k<8;k++)All=All.both(X.G[k]);
 WV3 rhs;for(int l=0;l<3;l++)for(int q=0;q<d;q++)if(X.rem[1<<l].test(q))rhs.put(l*d+q);
 bool entered=false,project_entered=false;
 auto one=[&](const vector<U>&J){
   entered=true;
   auto f=[&](U x){U z=0;for(int k=0;k<int(J.size());k++)z|=U(__builtin_parity(J[k]&x))<<k;return z;};
   E Q;for(auto t:A)Q.add(dy(f(t[p]),t[s],w));
   for(int l=0;l<3;l++){
     V v;for(int k=0;k<int(J.size());k++)v.add(dy(1u<<k,X.m[1<<l][J[k]],w));
     B y=0;if(!Q.solve(v,y))return false;
   }
   project_entered=true;
   vector<U> rays;for(U u=1;u<(1u<<ell);u++)if(!f(u))rays.push_back(u);
   assert(rays.size()==(1u<<cap)-1);
   vector<array<WV3,20>> cs(7*rays.size());
   for(int i=0;i<int(rays.size());i++)for(int j=0;j<w;j++){
     auto V=base.rem(dy(rays[i],1u<<j,w));
     for(int q=V.hi();q>=0;q=V.hi()){
       for(U bc=1;bc<8;bc++)for(int l=0;l<3;l++)if(bc>>l&1)cs[7*i+bc-1][j].put(l*d+q);
       V.clear(q);
     }
   }
   vector<pair<int,U>> S;
   const uint64_t before=exact3;
   auto test=[&](){
     ++exact3;WE3 H;
     for(int k=0;k<int(S.size());k++){
       auto [u,z]=S[k];
       for(int j=0;j<w;j++)H.insert(cs[7*u+z-1][j],Big(1)<<(k*w+j));
     }
     Big z=0;if(!H.solve(rhs,z))return false;
     O=A;
     V Z[3]{X.M[1],X.M[2],X.M[4]};
     for(int k=0;k<cap;k++){
       auto [u0,bc]=S[k];U u=rays[u0],v=U(z>>(k*w))&((1u<<w)-1);
       if(v){T t{};t[p]=u;t[s]=v;t[h]=(bc&1?C[0]:0)^(bc&2?C[1]:0)^(bc&4?C[2]:0);O.push_back(t);}
       for(int l=0;l<3;l++)if(bc>>l&1)Z[l].add(dy(u,v,w));
     }
     for(int l=0;l<3;l++){
       B u=0;assert(base.solve(Z[l],u));for(B s=u;s;s&=s-1)O[low(s)][h]^=C[l];
     }
     assert(O.size()<=X.n+cap&&replay(O));return true;
   };
   for(const auto&A:mixtures){
     function<bool(int,int,int)> go=[&](int k,int used,int j){
       if(exact3-before>25000)return false;
       if(k==8)return test();
       if(used==A[k])return go(k+1,0,0);
       for(int u=j;u+A[k]-used<=int(rays.size());u++){
          S.emplace_back(u,k);
          const bool ok=go(k,used+1,u+1);
          S.pop_back();if(ok)return true;
       }
       return false;
     };
     if(go(1,0,0))return true;
   }
   if(exact3-before>25000)boom3++;
   return false;
 };
 const bool hit=flags(All,ell,ell-cap,one);
 if(!entered)++ambient3;
 if(entered&&!project_entered)++projection3;
 if(project_entered)++pass3;
 return hit;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int lo=stoi(argv[1]),hi=stoi(argv[2]),mode=stoi(argv[3]),emit=stoi(argv[4]),maxr=stoi(argv[5]);assert(maxr==32||maxr==33);
 int id=0,read=0;uint64_t planes=0,tries=0;string l,q;
 set<tuple<Alg,int,K3>> seen;
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   istringstream L0(l);int seed,a,b,c,r;L0>>q>>seed>>a>>b>>c>>r;assert(r==33);
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   int i=id++;if(i<lo)continue;if(i>=hi)break;
   ++read;assert(replay(T));
   for(int h=0;h<3;h++)if(mode>>h&1){
     for(U x:event_rays(T,h)){
       Alg R=Quot(T,h,x).shrink(T);tidy(R);if(R.size()>32)continue;
       auto B0=event_rays(R,h);
       for(U y:B0){
         assert(!(y>>low(x)&1));
         Alg U0=Quot(R,h,y).shrink(R);tidy(U0);if(U0.size()>=R.size())continue;
         for(U z:event_rays(U0,h)){
           assert(!(z>>low(x)&1)&&!(z>>low(y)&1));
           Alg A=Quot(U0,h,z).shrink(U0);tidy(A);if(A.size()>=U0.size())continue;
           K3 K=rref({x,y,z});sort(A.begin(),A.end());
           ++planes;++typ3[h][A.size()];
           if(!seen.emplace(A,h,K).second){++seen3;continue;}
           if(i==lo&&(planes<10)){
             Alg H=A;
             for(U a:K)for(int w=0;w<4;w++)for(int j=0;j<5;j++)for(int c=0;c<2;c++){
               array<U,3> t{1u<<(2*w+c),1u<<(5*c+j),1u<<(4*j+w)};
               if(t[h]&(1u<<low(a))){t[h]=a;H.push_back(t);}
             }
             assert(replay(H));
           }
           Chart3 X(A,h,K,maxr);Alg O;
           if(search3(X,O)){
             cout<<"SUCCESS "<<i<<" axis "<<h<<" rays "<<x<<' '<<y<<' '<<z<<" rank "<<O.size()<<endl;
             for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
             return 0;
           }
         }
       }
     }
   }
   if((i+1)%emit==0){cout<<"progress "<<i+1<<" planes "<<planes<<" cases "<<total3<<" duplicate "<<seen3<<" lower "<<lower3<<" mixture "<<mix3<<" ambient "<<ambient3<<" projection "<<projection3<<" pass "<<pass3<<" choices "<<exact3<<" truncated "<<boom3<<" capskip "<<above3<<endl;}
 }
 cout<<"SUMMARY inputs "<<read<<" planes "<<planes<<" cases "<<total3<<" duplicate "<<seen3<<" lower "<<lower3<<" mixture "<<mix3<<" ambient "<<ambient3<<" projection "<<projection3<<" pass "<<pass3<<" choices "<<exact3<<" truncated "<<boom3<<" capskip "<<above3<<endl;
 for(int h=0;h<3;h++)for(auto [k,v]:typ3[h])cout<<h<<' '<<k<<' '<<v<<'\n';
}
