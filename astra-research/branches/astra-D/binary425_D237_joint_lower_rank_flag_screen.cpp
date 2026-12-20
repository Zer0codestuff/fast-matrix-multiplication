#define D235_LIBRARY
#include "binary425_D235_joint_two_ray_quotient.cpp"

struct Good {
 F g{};
 void put(U u){g[u/64]|=1ull<<(u%64);}
 bool at(U u)const{return (g[u/64]>>(u%64))&1;}
 int size()const{int n=0;for(auto u:g)n+=__builtin_popcountll(u);return n;}
 Good both(Good b)const{Good a;for(int k=0;k<16;k++)a.g[k]=b.g[k]&g[k];return a;}
};
bool flags(const Good&G,int ell,int aim,const function<bool(const vector<U>&)>&accept){
 if(G.size()<(1<<aim))return false;
 vector<U> basis,space{0};
 function<bool(int,U)> rec=[&](int k,U used){
   if(int(basis.size())==aim)return accept(basis);
   for(int h=k;h+aim-int(basis.size())<=ell;h++)
    for(U v=1u<<h;v<(2u<<h);v++)if(!(v&used)&&G.at(v)){
     bool ok=true;for(U u:space)if(!G.at(v^u)){ok=false;break;}if(!ok)continue;
     int n=space.size();for(int j=0;j<n;j++)space.push_back(space[j]^v);
     basis.push_back(v);
     bool found=rec(h+1,used|(1u<<h));
     basis.pop_back();space.resize(n);
     if(found)return true;
    }
   return false;
 };
 return rec(0,0);
}
uint64_t total0=0,weight0=0,ambient0=0,project0=0,exact0=0,repeated0=0,below0=0;
array<map<int,uint64_t>,3> typ;
int budget=32;
bool probe(const Alg&T,int h,U x,U y,Alg&O,set<tuple<Alg,int,U,U>>&seen){
 int p=low(x),q=low(y);assert(p!=q&&!(y>>p&1));if(x>>q&1)x^=y;
 Alg A=T;for(auto&t:A){if(t[h]>>p&1)t[h]^=x;if(t[h]>>q&1)t[h]^=y;}tidy(A);
 int n=A.size(),cap=budget-n;if(cap<3)return false;
 ++typ[h][n];if(cap>6){++below0;return false;}
 if(p>q){swap(p,q);swap(x,y);}
 sort(A.begin(),A.end());if(!seen.emplace(A,h,x,y).second){++repeated0;return false;}
 ++total0;
 int i=(h+1)%3,j=(h+2)%3;if(D[i]>D[j])swap(i,j);
 int ell=D[i],s=D[j],d=ell*s;
 V M[3]{target(h,p,i,j),target(h,q,i,j),{}};
 M[2]=M[0]^M[1];
 E base;for(int a=0;a<n;a++)base.add(dy(A[a][i],A[a][j],s),1ull<<a);
 B coeff[2]{};
 if(base.solve(M[0],coeff[0])&&base.solve(M[1],coeff[1])){
   O=A;
   for(int a=0;a<n;a++){if(coeff[0]>>a&1)O[a][h]^=x;if(coeff[1]>>a&1)O[a][h]^=y;}
   assert(replay(O));return true;
 }
 array<vector<U>,3> mx;for(auto &u:mx)u.resize(1u<<ell);
 for(int k=0;k<2;k++){
   for(int a=0;a<ell;a++)for(int b=0;b<s;b++)mx[k][1u<<a]|=U(M[k].test(a*s+b))<<b;
   for(U u=1;u<(1u<<ell);u++){const U del=u&(-u);if(del!=u)mx[k][u]=mx[k][del]^mx[k][u^del];}
 }
 for(U u=0;u<(1u<<ell);u++)mx[2][u]=mx[0][u]^mx[1][u];
 Good masks[3];
 for(U u=0;u<(1u<<ell);u++){
   U V0[20]{};
   if(mx[0][u]||mx[1][u])for(auto t:A)if(__builtin_parity(t[i]&u)){
     for(U x=t[j];x;){int k=31-__builtin_clz(x);if(V0[k])x^=V0[k];else{V0[k]=x;break;}}
   }
   for(int k=0;k<3;k++){
     U b=mx[k][u];while(b){int j=31-__builtin_clz(b);if(!V0[j])break;b^=V0[j];}
     if(!b)masks[k].put(u);
   }
 }
 int needs[3]{};int nsum=0;
 for(int k=0;k<3;k++){
   for(;needs[k]<=cap;needs[k]++){
     if(flags(masks[k],ell,ell-needs[k],[](const vector<U>&){return true;}))break;
   }
   if(needs[k]>cap){++weight0;return false;}
   nsum+=needs[k];
 }
 if(nsum>2*cap){++weight0;return false;}
 V rem[2]{base.rem(M[0]),base.rem(M[1])};
 WV rhs;for(int k=0;k<2;k++)for(int q=0;q<d;q++)if(rem[k].test(q))rhs.put(k*d+q);
 bool entered=false,project_entered=false;
 auto solveflag=[&](const vector<U>&C){
   entered=true;
   auto f=[&](U x){U z=0;for(int k=0;k<int(C.size());k++)z|=U(__builtin_parity(C[k]&x))<<k;return z;};
   E E1;for(auto t:A)E1.add(dy(f(t[i]),t[j],s));
   for(int k=0;k<2;k++){
      V R;for(int a=0;a<int(C.size());a++)R.add(dy(1u<<a,mx[k][C[a]],s));
      B v=0;if(!E1.solve(R,v))return false;
   }
   project_entered=true;
   vector<U> rays;for(U a=1;a<(1u<<ell);a++)if(!f(a))rays.push_back(a);
   assert(rays.size()==(1u<<cap)-1);
   vector<array<WV,20>> cs(3*rays.size());
   for(int i=0;i<int(rays.size());i++)for(int w=0;w<s;w++){
     auto V=base.rem(dy(rays[i],1u<<w,s));WV H[3];
     for(int q=V.hi();q>=0;q=V.hi()){H[0].put(q);H[1].put(d+q);H[2].put(q);H[2].put(d+q);V.clear(q);}
     for(int k=0;k<3;k++)cs[3*i+k][w]=H[k];
   }
   vector<pair<int,int>> selected;
   auto test=[&](){
     ++exact0;WE E2;
     for(int k=0;k<int(selected.size());k++){
       auto [u,z]=selected[k];
       for(int w=0;w<s;w++)E2.insert(cs[3*u+z-1][w],Big(1)<<(k*s+w));
     }
     Big z=0;if(!E2.solve(rhs,z))return false;
     O=A;
     V Z[2]{M[0],M[1]};
     for(int k=0;k<cap;k++){
       auto [u0,bc]=selected[k];U u=rays[u0],w=U(z>>(k*s))&((1u<<s)-1);
       if(w){array<U,3>t{};t[i]=u;t[j]=w;t[h]=(bc&1?x:0)^(bc&2?y:0);O.push_back(t);}
       for(int l=0;l<2;l++)if(bc>>l&1)Z[l].add(dy(u,w,s));
     }
     for(int l=0;l<2;l++){
       B u=0;assert(base.solve(Z[l],u));for(B s=u;s;s&=s-1)O[low(s)][h]^=(l==0?x:y);
     }
     assert(O.size()<=budget&&replay(O));return true;
   };
   for(int a=0;a<=cap;a++)for(int b=0;a+b<=cap;b++){
     int c=cap-a-b;
     if(a+c<needs[0]||b+c<needs[1]||a+b<needs[2])continue;
     int cnt[4]={0,a,b,c};
     function<bool(int,int,int)> go=[&](int k,int used,int j){
       if(k==4)return test();
       if(used==cnt[k])return go(k+1,0,0);
       for(int u=j;u+cnt[k]-used<=int(rays.size());u++){
          selected.emplace_back(u,k);
          const bool ok=go(k,used+1,u+1);
          selected.pop_back();if(ok)return true;
       }
       return false;
     };
     if(go(1,0,0))return true;
   }
   return false;
 };
 const bool hit=flags(masks[0].both(masks[1]).both(masks[2]),ell,ell-cap,solveflag);
 if(!entered)++ambient0;
 if(entered&&!project_entered)++project0;
 return hit;
}
#ifndef D237_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int lo=stoi(argv[1]),hi=stoi(argv[2]),mode=stoi(argv[3]),emit=stoi(argv[4]);

 set<tuple<Alg,int,U,U>> seen;if(argc>5)budget=stoi(argv[5]); assert(budget==32||budget==33); int id=0,read=0;uint64_t planes=0,tries=0;string l,q;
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
         if(probe(T,h,x,y,O,seen)){
           cout<<"SUCCESS "<<i<<" axis "<<h<<" rays "<<x<<' '<<y<<" rank "<<O.size()<<endl;
           for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
           return 0;
         }
       }
     }
   }
   if((i+1)%emit==0){cout<<"progress "<<i+1<<" planes "<<planes<<" checked "<<total0<<" repeated "<<repeated0<<" weight "<<weight0<<" ambient "<<ambient0<<" projection "<<project0<<" exact_choices "<<exact0<<" below27 "<<below0<<endl;}
 }
 cout<<"SUMMARY inputs "<<read<<" planes "<<planes<<" checked "<<total0<<" repeated "<<repeated0<<" weight "<<weight0<<" ambient "<<ambient0<<" projection "<<project0<<" exact_choices "<<exact0<<" below27 "<<below0<<endl;
 for(int h=0;h<3;h++)for(auto [k,v]:typ[h])cout<<h<<' '<<k<<' '<<v<<'\n';
}


#endif
