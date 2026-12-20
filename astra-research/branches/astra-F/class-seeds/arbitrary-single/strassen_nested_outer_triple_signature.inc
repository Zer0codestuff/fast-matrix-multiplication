using Signature=std::array<unsigned char,15>;
constexpr std::array<std::array<unsigned,3>,8> triple_reps={{{0,1,2},{0,1,3},{0,1,4},{0,1,5},{1,2,3},{1,2,4},{1,2,5},{1,2,6}}};
using Atlas=std::array<std::set<Signature>,triple_reps.size()>;
void collect(Atlas &A,const std::array<std::vector<unsigned>,7>& X,unsigned d) {
 for(unsigned s=0;s<triple_reps.size();s++){
  const auto B=triple_reps[s];Signature P{};
  for(unsigned m=1;m<8;m++){
   Lin N,R,C;
   for(unsigned j=0;j<X[B[0]].size();j++){
    unsigned z=0;
    for(unsigned t=m;t;t&=t-1){const auto u=X[B[__builtin_ctz(t)]][j];z^=u;R.add(u);}
    N.add(z);
   }
   for(unsigned t=m;t;t&=t-1){
    const auto &V=X[B[__builtin_ctz(t)]];
    for(unsigned k=0;k<d;k++){
     unsigned v=0;for(unsigned i=0;i<V.size();i++)v|=((V[i]>>k)&1)<<i;
     C.add(v);
    }
   }
   P[m-1]=std::min(N.r,4u);
   if(m==3||m==5||m==6||m==7){
    const unsigned j=m==3?0:m==5?1:m==6?2:3;
    P[7+j]=std::min(R.r,4u);P[11+j]=std::min(C.r,4u);
   }
  }
  A[s].insert(P);
 }
}
void print_atlas(const Atlas&A){
 for(unsigned s=0;s<A.size();s++){
  unsigned n=0;
  for(const auto &p:A[s]){
   bool maximal=true;
   for(const auto&q:A[s])if(p!=q){
    bool yes=true;for(unsigned i=0;i<p.size();i++)yes&=p[i]<=q[i];if(yes){maximal=false;break;}
   }
   if(maximal){
    n++;std::cout<<"profile";for(auto h:triple_reps[s])std::cout<<' '<<h;
    for(auto h:p)std::cout<<' '<<unsigned(h);
    std::cout<<'\n';
   }
  }
  std::cerr<<"profile orbit "<<s<<" distinct "<<A[s].size()<<" maximal "<<n<<'\n';
 }
}
