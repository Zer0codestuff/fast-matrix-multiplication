#define D161_LIBRARY
#include "binary425_D161_near_residual_pairspan_recovery.cpp"
int main(int argc,char **argv){
 ios::sync_with_stdio(false);int n,m,a,b,c,h,size;cin>>n>>m;
 vector<Alg>S(n,Alg(33));
 for(auto&A:S){for(auto&t:A){cin>>a>>b>>c;t={U(a),U(b),U(c)};}assert(replay(A));}
 int lo=stoi(argv[1]),hi=stoi(argv[2]),budget=stoi(argv[3]),rolls=stoi(argv[4]);
 long long checked=0,caps=0,new33=0;
 uint64_t nodes=0;uint64_t token=596823773;auto t0=chrono::steady_clock::now();mt19937_64 rnd(token);
 for(int k=0;k<m;k++){
  cin>>a>>b>>h>>size;
  if(k<lo||k>=hi)continue;
  Alg A=S[a];A.insert(A.end(),S[b].begin(),S[b].end());
  const int i=(h+1)%3,j=(h+2)%3;set<pair<U,U>>X;Alg V;
  for(auto t:A)if(X.emplace(t[i],t[j]).second)V.push_back(t);
  assert(int(V.size())==size);
  for(int z=0;z<rolls;z++){
   int e=0,caps0=0;
   if(z==1)reverse(V.begin(),V.end());
   if(z>1)shuffle(V.begin(),V.end(),rnd);
   auto A1=optimize(V,h,budget,8000,e,caps0,nodes);
   ++checked;caps+=caps0;
   if(A1.size()<=32){
    cout<<"SUCCESS "<<k<<' '<<a<<' '<<b<<' '<<h<<' '<<A1.size()<<endl;
    for(auto t:A1)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
    return 0;
   }
   if(A1.size()==33&&A1!=S[a]&&A1!=S[b]&&z==0){++new33;cout<<"NEW33 "<<k<<' '<<h<<' '<<A1.size()<<'\n';for(auto t:A1)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';}
  }
  if(k%100==99)cout<<"progress "<<k<<' '<<checked<<' '<<caps<<' '<<nodes<<' '<<new33<<' '<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 assert(cin);
 cout<<"NO_WITNESS "<<checked<<" caps "<<caps<<" nodes "<<nodes<<" neutral_recorded "<<new33<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
