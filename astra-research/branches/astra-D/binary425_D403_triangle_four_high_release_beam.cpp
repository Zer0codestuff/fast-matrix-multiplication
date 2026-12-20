#define D360_LIBRARY
#include "binary425_D360_synthetic_d19_triangle_beam.cpp"
#include <fstream>
struct Saved{vector<ABslot>H;array<Lift,3>L;};
struct E39{
 array<uint64_t,39>P{};array<bool,39>B{};bool add(uint64_t u,bool b){while(u){int j=63-__builtin_clzll(u);if(P[j])u^=P[j],b^=B[j];else{P[j]=u;B[j]=b;return true;}}return !b;}
 uint64_t solution(uint64_t guess){uint64_t w=0;for(int j=0;j<39;j++)if(!P[j])w|=guess&(1ull<<j);else if(B[j]^__builtin_parityll(P[j]&w))w|=1ull<<j;return w;}
};
struct Plant{
 St360 S;E39 E;array<Lift,3>L;int subset,one;
};
int main(int argc,char**argv){
 ifstream in(argv[1]);string t,sig;int r,g,j,k,width=stoi(argv[2]),count=stoi(argv[3]);vector<Saved>Src;
 while(in>>t){
  if(t!="TRI_HIGH"){getline(in,t);continue;}
  in>>r>>g>>j>>k;getline(in,t);for(int c=0;c<3;c++)getline(in,t);
  Saved S;for(int i=0;i<r;i++){U a,b;in>>t>>a>>b;assert(t=="HIGH");S.H.push_back(slot(a,b));}
  for(int c=0;c<3;c++){
   bool x,y;U a,b,p,q;in>>t>>x>>y>>a>>b>>p>>q;assert(t=="MIX");S.L[c]={x,y,x?slot(a,b):ABslot{},y?slot(p,q):ABslot{}};
  }
  Src.push_back(S);
 }
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 vector<int>I(1u<<18,-1);auto code=[](U a,U u,U b,U v){return a|(u<<4)|(b<<8)|(v<<13);};
 for(U a=1;a<16;a++)for(U u=1;u<16;u++)if(a!=u)for(U b=1;b<32;b++)for(U v=1;v<32;v++)if(b!=v){
  I[code(a,u,b,v)]=int(allH.size());allH.push_back({{a,b,u,v,{pm(a,b),pm(u,v),pm(a^u,b^v)},pm(a,v)},{tag(a,b),tag(u,v),tag(a^u,b^v)}});
 }
 vector<Plant>P;
 for(const auto&A:Src){
  for(int one=0;one<3;one++){
   bool ok=true;for(int c=0;c<3;c++)if(c!=one&&!(A.L[c].A&&A.L[c].B))ok=false;
   if(!ok||(!A.L[one].A&&!A.L[one].B))continue;
   for(int choose=0;choose<2;choose++){
    if(choose?!A.L[one].B:!A.L[one].A)continue;
    auto L=A.L;if(choose)L[one].A=false;else L[one].B=false;
    vector<ABslot>M;
    for(int c=0;c<3;c++){if(L[c].A)M.push_back(L[c].a);if(L[c].B)M.push_back(L[c].b);}assert(M.size()==5);
    for(int f=1;f<(1<<A.H.size());f++)if(__builtin_popcount(f)>=2){
     St360 R;
     auto add=[&](const ABslot&h){for(int c=0;c<3;c++)if(R.K[c].insert(h.x[c])){assert(R.F.insert(h.x[c]));assert(R.E.insert(h.x[c]));}};
     for(auto m:M)add(m);
     for(int z=0;z<int(A.H.size());z++)if(f>>z&1)add(A.H[z]);
     if(R.F.B.size()>=13)continue;
     E39 E;
     for(auto m:M)for(int c=0;c<3;c++)if(m.x[c]){U u=0;assert(R.K[c].coord(m.x[c],u));assert(E.add(uint64_t(u)<<(13*c),1));}
     for(int z=0;z<int(A.H.size());z++)if(f>>z&1){
      const auto&h=A.H[z];uint64_t u=0;for(int c=0;c<3;c++){U w=0;assert(R.K[c].coord(h.x[c],w));u|=(uint64_t(w)<<(13*c));}assert(E.add(u,0));
      auto [a,p]=PA(h.a);auto [v,b]=PB(h.b);assert(R.E.insert(h.z));int k=I[code(a,p,b,v)];assert(k>=0);R.high.push_back(k);
     }
     P.push_back({R,E,L,f,one});
    }
   }
  }
 }
 sort(P.begin(),P.end(),[](auto&a,auto&b){return 4*int(a.S.high.size())-int(a.S.F.B.size())>4*int(b.S.high.size())-int(b.S.F.B.size());});
 cout<<"PLANTS "<<P.size()<<" raw-harvest "<<Src.size()<<endl;set<vector<int>> seen;int done=0;
 for(auto R:P){
  for(int vari=0;vari<2;vari++){
   const auto sol=R.E.solution(vari?0x5ca13570dull:0);
   for(int j=0;j<3;j++)R.S.S[j]=(sol>>(13*j))&((1u<<R.S.K[j].B.size())-1);
   auto sig=basis_sig(R.S);if(!seen.insert(sig).second)continue;
   cout<<"START "<<done<<" high "<<R.S.high.size()<<" lanes "<<R.S.F.B.size()<<" subset "<<R.subset<<" one "<<R.one<<endl;
   Alg O;if(run(R.S,R.L,width,1049+done*317,O)){cout<<"EXACT_SUCCESS_TERMS "<<O.size()<<endl;for(auto u:O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';return 0;}
   if(++done>=count)break;
  }
  if(done>=count)break;
 }
 cout<<"SUMMARY "<<done<<" beam jobs, nodes "<<nodes<<" geometric leaves "<<full<<endl;
 for(int i=0;i<8;i++)cout<<i<<' '<<hist[i]<<'\n';
}
