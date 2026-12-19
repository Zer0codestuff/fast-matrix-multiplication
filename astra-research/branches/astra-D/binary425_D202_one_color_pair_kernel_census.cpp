#define D196_LIBRARY
#include "binary425_D196_rank32_one_color_partial_generation.cpp"
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,emit=stoi(argv[1]);string l;map<array<int,3>,int>C;
 while(getline(cin,l)){
   if(!l.starts_with("PARTIAL "))continue;
   istringstream L0(l);string q;int seed,v,c,r;L0>>q>>seed>>v>>c>>r;assert(r==32);
   Alg T(32);for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   array<vector<B>,3>K;
   for(int h=0;h<3;h++){
      int i=(h+1)%3,j=(h+2)%3;E S;
      for(int q=0;q<32;q++){V N0=dy(T[q][i],T[q][j],D[j]);B u=0;if(S.solve(N0,u))K[h].push_back(u^(1ull<<q));else S.add(N0,1ull<<q);}
   }
   assert(K[2].empty()); // full-rank orphan map uses all projected AB relations.
   array<int,3>ranks{int(K[0].size()),int(K[1].size()),int(K[2].size())};
   ++C[ranks];++n;
   if(emit>0&&(K[0].size()||K[1].size())){
      --emit;cout<<"PARTIAL "<<seed<<' '<<v<<' '<<c<<" 32"<<'\n';
      for(auto t:T)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
      for(int h=0;h<3;h++){cout<<"KERNEL "<<h;for(B u:K[h])cout<<' '<<u;cout<<'\n';}
   }
   if(n%10000==0)cout<<"progress "<<n<<endl;
 }
 cout<<"SUMMARY "<<n<<endl;
 for(auto [r,c]:C)cout<<r[0]<<' '<<r[1]<<' '<<r[2]<<' '<<c<<endl;
}
