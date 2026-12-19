#define D161_LIBRARY
#include "binary425_D161_near_residual_pairspan_recovery.cpp"
#include <unordered_map>
#include <memory>
struct Global{
 array<B,25>a{};
 int hi()const{for(int j=24;j>=0;j--)if(a[j])return 64*j+63-__builtin_clzll(a[j]);return -1;}
 void set(int j){a[j/64]|=B(1)<<(j%64);}
 void add(const Global&x){for(int j=0;j<25;j++)a[j]^=x.a[j];}
};
struct Span{
 array<Global,1600>P{};int r=0;
 void add(Global x){for(int j;(j=x.hi())>=0;){if(P[j].hi()<0){P[j]=x;r++;return;}x.add(P[j]);}}
 bool has(Global x){for(int j;(j=x.hi())>=0;){if(P[j].hi()<0)return false;x.add(P[j]);}return true;}
};
array<U,4> R(U c){
 array<U,4>H{};
 for(int i=0;i<4;i++)for(int j=0;j<5;j++)H[i]|=((c>>(4*j+i))&1)<<j;
 return H;
}
int rk(U c){
 auto H=R(c);array<U,5>E{};int r=0;
 for(U x:H)while(x){int j=31-__builtin_clz(x); if(E[j]) x^=E[j];else{E[j]=x;r++;break;}}
 return r;
}
struct Cut{
 U m;array<int16_t,256>A;array<int16_t,1024>B0;
 Cut(U mask):m(mask){
  array<U,5>E{},F{};vector<U>V;
  array<U,4> X{};int r=0;
  auto Y=R(mask);
  for(int i=0;i<4;i++){
   U x=Y[i],y=0;
   while(x){int j=31-__builtin_clz(x);if(E[j]){x^=E[j];y^=F[j];}else{F[j]=U(1)<<r;E[j]=x;V.push_back(x);y^=F[j];r++;break;}}
   X[i]=y;
  }
  assert(r==rk(mask));array<int,16>C;array<int,32>D0;C.fill(-1);D0.fill(-1);
  for(U z=0;z<(1u<<r);z++){
    U p=0,q=0;
    for(int i=0;i<4;i++)p|=__builtin_parity(X[i]&z)<<i;
    for(U u=z;u;u&=u-1)q^=V[low(u)];
    assert(C[p]==-1&&D0[q]==-1);C[p]=D0[q]=int(z);
  }
  for(U a=0;a<256;a++){
   U u=0,v=0;for(int j=0;j<4;j++){u|=((a>>(2*j))&1)<<j;v|=((a>>(2*j+1))&1)<<j;}
   A[a]=(C[u]<0||C[v]<0)?-1:C[u]+(C[v]<<4);
  }
  for(U b=0;b<1024;b++){int v=D0[b&31],w=D0[b>>5];B0[b]=(v<0||w<0)?-1:v+(w<<4);}
 }
};
Global place(const V&L,U w){
 Global G;
 for(int k=0;k<80;k++)if(L.test(k))for(U v=w;v;v&=v-1)G.set(20*k+low(v));
 return G;
}
Global target(){
 Global z;
 for(int i=0;i<4;i++)for(int j=0;j<2;j++)for(int k=0;k<5;k++)z.set(((2*i+j)*10+5*j+k)*20+4*k+i);
 return z;
}
#ifdef D169_PHYS
#include "binary425_D171_tight_physical_subformat_confinement.hpp"
#endif
#ifndef D169_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&(r==32||r==33));T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 vector<uint8_t>rank(1<<20);for(U q=1;q<(1<<20);q++)rank[q]=2*rk(q);
 unordered_map<U,unique_ptr<Cut>>Cache;
 const int lo=stoi(argv[1]),hi=stoi(argv[2]);
 int bad=0,local=0,global=0,pass=0,phys=0;
#ifdef D169_PHYS
 PhysTest filter;
#endif
 for(int k=lo;k<min(n,hi);k++){
   const auto&A=S[k];array<vector<Cut*>,33> J;
   array<U,32> PA,PB;PA.fill((1u<<16)-1);PB.fill(~U(0));
#ifdef D169_PHYS
   if(A.size()==32){int t=0,k0=0;array<U,4> cert;
     if(filter.reject(A,PA,PB,t,k0,cert)){cout<<"physical "<<k<<' '<<k0<<' '<<cert[0]<<' '<<cert[1]<<' '<<cert[2]<<' '<<cert[3]<<endl;phys++;continue;}}
#endif
   array<B,20>P{};
   for(int i=0;i<int(A.size());i++)for(U s=A[i][2];s;s&=s-1)P[low(s)]|=B(1)<<i;
   int t=0;B x=0;U q=0;
   for(int a=1;a<(1<<20);a++){
      int j=low(a);x^=P[j];q^=U(1)<<j;
      if(wt(x)<rank[q]){cout<<"bad "<<k<<' '<<q<<' '<<x<<' '<<int(rank[q])<<endl;bad++;t=-1;break;}
      if(wt(x)==rank[q]){
         if(!Cache.contains(q))Cache[q]=make_unique<Cut>(q);
         const auto& p=Cache.at(q);for(B u=x;u;u&=u-1)J[low(u)].push_back(p.get());
         t++;
      }
   }
   if(t<0){assert(A.size()!=33);continue;}
   Span H;Global z=target();B catalog=0;bool outside=false;
   for(int i=0;i<int(A.size());i++){
      U w=A[i][2];
      if(A.size()==33)for(auto q:J[i])assert(q->A[A[i][0]]>=0&&q->B0[A[i][1]]>=0&&__builtin_parity(q->A[A[i][0]]&q->B0[A[i][1]]));
      if(J[i].empty()&&(A.size()==33||(PA[i]==((1u<<16)-1)&&PB[i]==~U(0)))){
         for(int j=0;j<80;j++){V e;e.set(j);if(H.r<1600)H.add(place(e,w));}
         catalog+=255*1023;
         continue;
      }
      vector<U> A0,B0;vector<int> ac,bc;
      for(U a=1;a<256;a++){bool p=true;
      if(A.size()==32){U u=0,v=0;for(int j=0;j<4;j++){u|=((a>>(2*j))&1)<<j;v|=((a>>(2*j+1))&1)<<j;}p=(PA[i]>>u&1)&&(PA[i]>>v&1);}for(auto q:J[i])if(q->A[a]<0){p=false;break;}if(p)A0.push_back(a);}
      for(U b=1;b<1024;b++){bool p=A.size()==33||((PB[i]>>(b&31)&1)&&(PB[i]>>(b>>5)&1));for(auto q:J[i])if(q->B0[b]<0){p=false;break;}if(p)B0.push_back(b);}
      E F;V orig;bool any=false;
      for(U a:A0)for(U b:B0){
         bool ok=true;for(auto q:J[i])if(!__builtin_parity(q->A[a]&q->B0[b])){ok=false;break;}
         if(!ok)continue;
         ++catalog;V D0=dy(a,b,10);
         if(!any){orig=D0;any=true;}
         else F.add(D0^orig);
      }
      if(!any){cout<<"empty "<<k<<' '<<i<<" tight "<<t<<" allowed "<<A0.size()<<' '<<B0.size()<<endl;
#ifdef D169_PROOF
         cout<<"CUT_CERT "<<k<<' '<<i<<' '<<J[i].size();for(auto p:J[i])cout<<' '<<p->m;cout<<endl;
#endif
         local++;outside=true;break;}
      z.add(place(orig,w));
      if(H.r<1600)for(auto D0:F.Q)H.add(place(D0,w));
   }
   if(outside){assert(A.size()!=33);continue;}
   if(!H.has(z)){assert(A.size()!=33);cout<<"affine "<<k<<" tight "<<t<<" rank "<<H.r<<" catalog "<<catalog<<endl;global++;}
   else{cout<<"survives "<<k<<" tight "<<t<<" rank "<<H.r<<" catalog "<<catalog<<endl;pass++;}
 }
 cout<<"SUMMARY bad "<<bad<<" empty "<<local<<" affine "<<global<<" survives "<<pass<<" physical "<<phys<<" unique_tight_cut_catalog "<<Cache.size()<<endl;
}
#endif
