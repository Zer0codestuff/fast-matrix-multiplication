#define D197_LIBRARY
#include "binary425_D197_one_color_partial_bridge_search.cpp"
using F=array<B,16>;
struct Cand {vector<U> u; F mask{};};
array<array<vector<Cand>,3>,11> X;
void make(int ell,int r){
 vector<vector<U>> annih;
 if(r==0)annih.push_back({});
 if(r==1)for(U a=1;a<(1u<<ell);a++)annih.push_back({a});
 if(r==2)for(U a=1;a<(1u<<ell);a++)for(U b=a+1;b<(1u<<ell);b++)if((a^b)>b)annih.push_back({a,b});
 for(auto &Z:annih){
   Cand C;U S[10]{};
   for(U q=1;q<(1u<<ell);q++){
     if(any_of(Z.begin(),Z.end(),[&](U x){return __builtin_parity(q&x);}))continue;
     C.mask[q/64]|=1ull<<(q%64);
     for(U x=q;x;){int k=31-__builtin_clz(x);if(S[k])x^=S[k];else{S[k]=x;C.u.push_back(q);break;}}
   }
   assert(int(C.u.size())==ell-r);X[ell][r].push_back(move(C));
 }
}
U transpose_word(U c,int a,int b){
 U z=0;for(int i=0;i<a;i++)for(int j=0;j<b;j++)z|=((c>>(i*b+j))&1)<<(j*a+i);return z;
}
uint64_t scalar_cut_masks=0,exact_quotients=0,zero_candidates=0;
array<map<int,uint64_t>,3> vals,unique_scanned;
V target(int h,int p,int i,int j){
 // A index physical row*2+inner, B index inner*5+physical col,
 // W is physical col*4+physical row.
 V M;
 for(int a=0;a<4;a++)for(int b=0;b<5;b++)for(int c=0;c<2;c++){
   int u[3]{2*a+c,5*c+b,4*b+a};if(u[h]==p)M.set(D[j]*u[i]+u[j]);
 }
 return M;
}
bool try_one(const Alg&A,const Quot&q,Alg&O){
 const int p=q.i,s=q.j,ell=D[p],w=D[s],r=32-A.size();
 assert(r>=0&&r<=2);
 const auto M=q.miss;
 const auto TM=target(q.h,q.pivot,p,s);assert(TM.a==M.a);
 if(!r){
    ++scalar_cut_masks;
    E H;for(int i=0;i<int(A.size());i++)H.add(dy(A[i][p],A[i][s],w),1ull<<i);
    B y=0;if(!H.solve(M,y)){++zero_candidates;return false;}
    O=A;for(B u=y;u;u&=u-1)O[low(u)][q.h]^=q.g;
    assert(O.size()==32&&replay(O));return true;
 }
 vector<U> E0(1u<<ell);
 for(int i=0;i<ell;i++){U u=0;for(int j=0;j<w;j++)u|=U(M.test(w*i+j))<<j;E0[1u<<i]=u;}
 for(U u=1;u<(1u<<ell);u++){const U del=u&(-u);if(del!=u)E0[u]=E0[del]^E0[u^del];}
 F Fail{};
 for(U u=1;u<(1u<<ell);u++){
   U M0=E0[u];if(!M0)continue;
   U V0[20]{};
   for(auto t:A)if(__builtin_parity(t[p]&u)){
      for(U x=t[s];x;){int k=31-__builtin_clz(x);if(V0[k])x^=V0[k];else{V0[k]=x;break;}}
   }
   for(U x=M0;x;){int k=31-__builtin_clz(x);if(!V0[k]){Fail[u/64]|=1ull<<(u%64);break;}x^=V0[k];}
 }
 const int blocks=(1<<ell)/64;bool had=false;
 for(auto&C:X[ell][r]){
   bool ban=false;for(int b=0;b<blocks;b++)if(C.mask[b]&Fail[b]){ban=true;break;}
   if(ban)continue;
   had=true;++exact_quotients;
   auto f=[&](U x){U z=0;for(int k=0;k<int(C.u.size());k++)z|=U(__builtin_parity(C.u[k]&x))<<k;return z;};
   E E1;
   for(int a=0;a<int(A.size());a++)E1.add(dy(f(A[a][p]),A[a][s],w),1ull<<a);
   V R;
   for(int k=0;k<int(C.u.size());k++)R.add(dy(1u<<k,E0[C.u[k]],w));
   B y=0;if(!E1.solve(R,y))continue;
   V T=M;for(B u=y;u;u&=u-1){auto t=A[low(u)];T.add(dy(t[p],t[s],w));}
   // The residual has column space in the chosen r-plane iff the
   // projected equality holds. Extract its row basis and coefficient matrix.
   E R0;vector<U> W;U a0[2]{};
   for(int i=0;i<ell;i++){
     U b=0;for(int j=0;j<w;j++)b|=U(T.test(w*i+j))<<j;
     V H;H.a[0]=b;B z=0;
     if(!R0.solve(H,z)){assert(int(W.size())<r);R0.add(H,1ull<<W.size());z=1ull<<W.size();W.push_back(b);}
     for(B u=z;u;u&=u-1)a0[low(u)]|=1u<<i;
   }
   O=A;for(B u=y;u;u&=u-1)O[low(u)][q.h]^=q.g;
   for(int k=0;k<int(W.size());k++){array<U,3> t{};t[p]=a0[k];t[s]=W[k];t[q.h]=q.g;O.push_back(t);}
   assert(O.size()<=32&&replay(O));return true;
 }
 if(!had)++zero_candidates;
 ++scalar_cut_masks;
 return false;
}
#ifndef D232_LIBRARY
int main(int argc,char**argv){
 int lo=stoi(argv[1]),hi=stoi(argv[2]),mode=stoi(argv[3]),emit=stoi(argv[4]);
 for(int a:{8,10})for(int b=1;b<=2;b++)make(a,b);
 int id=0,read=0;string l;
 set<pair<Alg,pair<int,U>>> seen;
 string q;ios::sync_with_stdio(false);
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   istringstream L0(l);int seed,a,b,c,r;L0>>q>>seed>>a>>b>>c>>r;assert(r==33);
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   int i=id++;if(i<lo)continue;if(i>=hi)break;
   ++read;assert(replay(T));
   for(int h=0;h<3;h++)if(mode>>h&1){
     int u=(h+1)%3,v=(h+2)%3;unordered_set<U> rays;
     for(int i=0;i<33;i++){
       rays.insert(T[i][h]);
       for(int j=0;j<i;j++)if(T[i][u]==T[j][u]||T[i][v]==T[j][v]){
         U x=T[i][h]^T[j][h];if(x)rays.insert(x);
       }
     }
     for(U x:rays){
       Quot Q(T,h,x);Alg A=Q.shrink(T);tidy(A);++vals[h][A.size()];if(A.size()>32)continue;
       Alg O;sort(A.begin(),A.end());
       if(A.size()<32&&!seen.insert({A,{h,x}}).second)continue;
       ++unique_scanned[h][A.size()];
       if(A.size()<30)continue;
       if(try_one(A,Q,O)){
          cout<<"SUCCESS "<<i<<" axis "<<h<<" ray "<<x<<" rank "<<O.size()<<endl;
          for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
          return 0;
       }
     }
   }
   if((i+1)%emit==0){cout<<"progress "<<i+1<<" scalar "<<scalar_cut_masks<<" zero "<<zero_candidates<<" exact_q "<<exact_quotients<<" seen "<<seen.size()<<endl;}
 }
 cout<<"SUMMARY inputs "<<read<<" scalar "<<scalar_cut_masks<<" zero "<<zero_candidates<<" exact_q "<<exact_quotients<<" unique "<<seen.size()<<endl;
 for(int h=0;h<3;h++){for(auto [k,v]:vals[h])cout<<h<<' '<<k<<' '<<v<<' '<<unique_scanned[h][k]<<'\n';}
}

#endif
