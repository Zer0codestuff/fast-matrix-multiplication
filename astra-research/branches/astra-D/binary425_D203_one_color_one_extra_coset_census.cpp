#define D196_LIBRARY
#include "binary425_D196_rank32_one_color_partial_generation.cpp"
using Canon=vector<array<B,4>>;
Canon canonical(const E&X){
 vector<V>P=X.Q;sort(P.begin(),P.end(),[](auto a,auto b){return a.hi()<b.hi();});
 Canon C;
 for(int i=0;i<int(P.size());i++){
    for(int j=i-1;j>=0;j--)if(P[i].test(P[j].hi()))P[i].add(P[j]);
    C.push_back(P[i].a);
 }
 return C;
}
bool outside(const Alg&A,Alg&O,Canon& C,int &catalog_size,bool census){
 V miss;for(int i=0;i<4;i++)miss.set((2*i+1)*20+16+i);
 E Q;for(int j=0;j<int(A.size());j++)Q.add(dy(A[j][0],A[j][2],20),1ull<<j);
 V R=Q.rem(miss);assert(R.hi()>=0);
 array<array<V,20>,8>P{};
 for(int i=0;i<8;i++)for(int j=0;j<20;j++){V z;z.set(i*20+j);P[i][j]=Q.rem(z);}
 array<V,20>L{};U a=0;
 for(int k=1;k<256;k++){
    int j=low(k);a^=1u<<j;
    E H;vector<B>empty;
    for(int u=0;u<20;u++){
      L[u].add(P[j][u]);B z=0;
      if(H.solve(L[u],z))empty.push_back(z^(1ull<<u));
      else H.add(L[u],1ull<<u);
    }
    B c=0;if(!H.solve(R,c))continue;
    int extra=1<<empty.size();catalog_size+=extra;
    if(O.empty()){
      B sol=0;assert(Q.solve(miss^dy(a,U(c),20),sol));
      O=A;for(B s=sol;s;s&=s-1)O[low(s)][1]^=1u<<9;
      O.push_back({a,1u<<9,U(c)});assert(O.size()==33&&replay(O));tidy(O);
      E S;for(auto t:O)S.add(dy(t[0],t[2],20));
      C=canonical(S);
      if(!census)return true;
    }
 }
 return !O.empty();
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,s=0,lo=stoi(argv[1]),hi=stoi(argv[2]),mode=stoi(argv[3]);
 string l;uint64_t total=0;int pos=0,emitted=0;set<Canon> Seen;
 while(getline(cin,l)){
   if(!l.starts_with("PARTIAL "))continue;
   istringstream L0(l);string q;int seed,v,c,r;L0>>q>>seed>>v>>c>>r;assert(r==32);
   Alg T(32);for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   int i=s++;if(i<lo)continue;if(i>=hi)break;
   assert(exact_partial(T));++n;
   Alg O;Canon C;int d=0;
   if(outside(T,O,C,d,bool(mode))){
     ++pos;total+=d;
     if(O.size()<=32){
       cout<<"SUCCESS "<<i<<' '<<seed<<' '<<v<<' '<<c<<" rank "<<O.size()<<endl;
       for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
     }
     if(Seen.insert(C).second){
       ++emitted;
       cout<<"NEW33 "<<i<<' '<<seed<<' '<<v<<' '<<c<<" 33"<<'\n';
       for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
     }
   }
   if(n%500==0)cout<<"progress "<<i<<" feasible "<<pos<<" distinct "<<emitted<<" first_found_count "<<total<<endl;
 }
 cout<<"SUMMARY "<<n<<" feasible "<<pos<<" distinct "<<emitted<<" first_found_count "<<total<<endl;
}
