struct PairSupport { U A,B; };
PairSupport support(U q){
  auto X=R(q);U A=1,B0=1;
  for(int j=0;j<5;j++){
    U u=0;for(int i=0;i<4;i++)u|=((X[i]>>j)&1)<<i;
    U z=A;for(U s=A;s;s&=s-1)z|=1u<<(low(s)^u);A=z;
  }
  for(int i=0;i<4;i++){U u=X[i],z=B0;for(U s=B0;s;s&=s-1)z|=1u<<(low(s)^u);B0=z;}
  return {A,B0};
}
bool intersect(U q,U m,const vector<PairSupport>& C,array<PairSupport,32>& P){
    const auto c=C[q];
    for(U t=m;t;t&=t-1){int s=low(t);P[s].A&=c.A;P[s].B&=c.B;if(P[s].A==1||P[s].B==1)return false;}
    return true;
}
