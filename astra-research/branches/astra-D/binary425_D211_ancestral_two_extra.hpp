bool ancestral_two(Alg A,const Alg&T0,Alg& O,int& cosets){
 assert(A.size()==30);
 V miss;for(int i=0;i<4;i++)miss.set((2*i+1)*20+16+i);
 E Q;for(int j=0;j<int(A.size());j++)Q.add(dy(A[j][0],A[j][2],20),1ull<<j);
 V R=Q.rem(miss);assert(R.hi()>=0);
 E D0;
 for(auto t:T0){
   V y=Q.rem(dy(t[0],t[2],20));B z=0;
   if(!D0.solve(y,z))D0.add(y,1ull<<D0.Q.size());
 }
 B rhs=0;assert(D0.solve(R,rhs));assert(rhs&&D0.Q.size()<=6);
 cosets=D0.Q.size();
 vector<pair<U,U>> reps(1u<<cosets);
 auto build=[&](U a,U b,U c,U d){
   V y=miss^dy(a,b,20)^dy(c,d,20);
   B base=0;assert(Q.solve(y,base));
   O=A;for(B s=base;s;s&=s-1)O[low(s)][1]^=1u<<9;
   if(b)O.push_back({a,1u<<9,b});
   if(d)O.push_back({c,1u<<9,d});
   assert(O.size()<=32&&replay(O));return true;
 };
 for(auto t:T0){
    B z=0;assert(D0.solve(Q.rem(dy(t[0],t[2],20)),z));if(!z)continue;
    if(z==rhs)return build(t[0],t[2],0,0);
    auto [a,b]=reps[z^rhs];if(b)return build(a,b,t[0],t[2]);
    reps[z]={t[0],t[2]};
 }
 E S=Q;for(V y:D0.Q)S.add(y);
 array<array<V,20>,8>P{};
 for(int i=0;i<8;i++)for(int j=0;j<20;j++){V z;z.set(i*20+j);P[i][j]=S.rem(z);}
 array<V,20>L{};U a=0;
 for(int k=1;k<256;k++){
    int j=low(k);a^=1u<<j;E F;vector<B>ker;
    for(int u=0;u<20;u++){
      L[u].add(P[j][u]);B z=0;
      if(F.solve(L[u],z))ker.push_back(z^(1ull<<u));
      else F.add(L[u],1ull<<u);
    }
    vector<B>K{0};for(B x:ker){int k=K.size();for(int i=0;i<k;i++)K.push_back(K[i]^x);}
    for(U w:K)if(w){
       B z=0;assert(D0.solve(Q.rem(dy(a,w,20)),z));if(!z||reps[z].second)continue;
       if(z==rhs)return build(a,w,0,0);
       auto [b,c]=reps[z^rhs];if(c)return build(a,w,b,c);
       reps[z]={a,w};
    }
 }
 return false;
}
