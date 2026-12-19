struct Subspace{
 U mask;vector<U>B;
};
vector<Subspace> spaces(int d){
 vector<Subspace>O{{1,{}}};set<U> seen{1};
 for(int i=0;i<int(O.size());i++)for(U u=1;u<(1u<<d);u++){
   auto Q=O[i];
   if((Q.mask>>u)&1)continue;
   U n=Q.mask;for(U s=Q.mask;s;s&=s-1)n|=U(1)<<(low(s)^u);
   if(seen.insert(n).second){Q.mask=n;Q.B.push_back(u);O.push_back(Q);}
 }
 return O;
}
int lb(int a,int b){
 if(a>b)swap(a,b);
 if(a==1)return 2*b;
 if(a==2)return (7*b+1)/2;
 if(a==3)return (24*b+6)/5;
 if(a==4)return b==4?26:32;
 assert(false);return 0;
}
struct PhysTest{
 struct Restrict{U A,B;int bound;vector<U>cuts;};
 vector<Restrict> cuts;
 PhysTest(){
   auto A=spaces(4),B=spaces(5);assert(A.size()==67&&B.size()==374);
   for(auto&a:A)if(a.B.size())for(auto&b:B)if(b.B.size()){
      if(a.B.size()==4&&b.B.size()==5)continue; // full lower is not needed critically
      Restrict Q{a.mask,b.mask,lb(a.B.size(),b.B.size()),{}};
      for(U u:a.B)for(U v:b.B)Q.cuts.push_back(U(u)+(U(v)<<4));
      cuts.push_back(Q);
   }
   assert(cuts.size()==24617);
 }
 static U Wq(const array<B,20>&P,U a,U b){
   B e=0;for(U u=a;u;u&=u-1)for(U v=b;v;v&=v-1)e^=P[4*low(v)+low(u)];
   assert(!(e>>32));return U(e);
 }
 bool reject(const Alg&A,array<U,32>&PA,array<U,32>&PB,int &tight,int &kind,std::array<U,4>&proof)const{
   assert(A.size()==32);array<B,20>P{};
   for(int j=0;j<32;j++)for(U s=A[j][2];s;s&=s-1)P[low(s)]|=B(1)<<j;
   array<U,512>Q{};
   for(U a=1;a<16;a++)for(U b=1;b<32;b++)Q[(b<<4)|a]=Wq(P,a,b);
   PA.fill((1u<<16)-1);PB.fill(~U(0));
   for(auto& K:cuts){
     U w=0;for(U s:K.cuts)w|=Q[s];
     int r=wt(w);
     if(r<K.bound){kind=1;proof={K.A,K.B,w,U(K.bound)};return true;}
     if(r==K.bound){
       for(U s=w;s;s&=s-1){
         int j=low(s);PA[j]&=K.A;PB[j]&=K.B;
         if(PA[j]==1||PB[j]==1){kind=2;proof={K.A,K.B,U(j),U(tight)};return true;}
       }
       ++tight;
     }
   }
   return false;
 }
};
