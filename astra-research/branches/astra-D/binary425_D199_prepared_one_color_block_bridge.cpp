#define D198_LIBRARY
#include "binary425_D198_shared_B_multi_group_idempotent_lift.cpp"
bool union_gate(const Alg&A){
 E Q;map<U,vector<int>>G;for(int j=0;j<int(A.size());j++)G[A[j][1]].push_back(j);
 for(auto [b,I]:G)for(int i:I)for(int j:I)Q.add(dy(A[i][0],A[j][2],20));
 V y;for(int i=0;i<4;i++)y.set((2*i+1)*20+16+i);
 B z=0;return Q.solve(y,z);
}
#ifndef D199_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,s=0,lo=stoi(argv[1]),hi=stoi(argv[2]),mode=stoi(argv[3]);
 string l;uint64_t nodes=0;int caps=0,gate=0,all=0,small=0;
 while(getline(cin,l)){
   if(!l.starts_with("PARTIAL "))continue;
   istringstream L0(l);string q;int seed,v,c,r;L0>>q>>seed>>v>>c>>r;assert(r==32);
   Alg T(32);for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   int i=s++;if(i<lo)continue;if(i>=hi)break;
   assert(exact_partial(T));++n;
   unordered_set<B>seen;
   auto test=[&](Alg A,int prep){
      if(!seen.insert(scheme_hash(A)).second)return false;
      ++all;
      if(A.size()<32){++small;Alg O;if(lift_missing(A,O)){
        cout<<"SUCCESS "<<i<<' '<<prep<<" rank "<<O.size()<<" small"<<endl;
        for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return true;}}
      if(!union_gate(A))return false;
      ++gate;Alg O;int d=0,g=0;uint64_t z=0;bool cap=false;
      if(group_lift(A,O,50000,z,cap,d,g)){
        cout<<"SUCCESS "<<i<<' '<<prep<<" rank "<<O.size()<<" group"<<endl;
        for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return true;}
      caps+=cap;nodes+=z;return false;
   };
   vector<array<int,3>>M;int m=moves(T,M);
   for(auto J:M){
      if(J[2]==1)continue;
      for(int d=0;d<2;d++){
         auto A=T;flip(A,J,d);
         if(test(A,1))return 0;
         if(mode<2)continue;
         vector<array<int,3>>M2;moves(A,M2);
         for(auto K:M2)if(K[2]!=1)for(int e=0;e<2;e++){auto B=A;flip(B,K,e);if(test(B,2))return 0;}
      }
   }
   if(n%150==0)cout<<"progress "<<i<<" all "<<all<<" eligible "<<gate<<" caps "<<caps<<" small "<<small<<endl;
 }
 cout<<"SUMMARY "<<n<<" all "<<all<<" eligible "<<gate<<" caps "<<caps<<" small "<<small<<" nodes "<<nodes<<endl;
}
#endif
