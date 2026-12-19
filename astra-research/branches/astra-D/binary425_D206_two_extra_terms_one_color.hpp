bool two_extra(Alg A,Alg& O){
 assert(A.size()<=30);
 V miss;for(int i=0;i<4;i++)miss.set((2*i+1)*20+16+i);
 E Q;for(int j=0;j<int(A.size());j++)Q.add(dy(A[j][0],A[j][2],20),1ull<<j);
 V R=Q.rem(miss);
 array<array<V,20>,8>P{};
 for(int i=0;i<8;i++)for(int j=0;j<20;j++){V z;z.set(i*20+j);P[i][j]=Q.rem(z);}
 vector<array<V,20>>L(256);
 for(int i=1;i<256;i++){
    int j=low(i);U a=i&(i-1);
    for(int k=0;k<20;k++)L[i][k]=L[a][k]^P[j][k];
 }
 for(U a=1;a<256;a++){
   E G;for(int j=0;j<20;j++)G.add(L[a][j],1ull<<j);
   for(U b=a+1;b<256;b++){
      if((a^b)<b)continue;
      E F=G;for(int j=0;j<20;j++)F.add(L[b][j],1ull<<(20+j));
      B sol=0;if(!F.solve(R,sol))continue;
      U w=sol&((1u<<20)-1),u=sol>>20;
      V q=miss^dy(a,w,20)^dy(b,u,20);
      B base=0;assert(Q.solve(q,base));
      O=A;for(B s=base;s;s&=s-1)O[low(s)][1]^=1u<<9;
      if(w)O.push_back({a,1u<<9,w});
      if(u)O.push_back({b,1u<<9,u});
      assert(O.size()<=32&&replay(O));return true;
   }
 }
 return false;
}
