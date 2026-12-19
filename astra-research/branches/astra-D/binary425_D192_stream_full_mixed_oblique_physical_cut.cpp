#define D181_LIBRARY
#include "binary425_D181_rank28_physical_column_projection.cpp"
#include <sstream>
U trans(U c,int a,int b){
 U z=0;for(int i=0;i<a;i++)for(int j=0;j<b;j++)z|=((c>>(i*b+j))&1)<<(j*a+i);return z;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int lo=stoi(argv[1]),hi=stoi(argv[2]);
 int n=0,id=0,newcharts=0;set<Alg> seen;map<pair<int,int>,int>C;
 vector<Gauge>G;for(U v=1;v<32;v++)G.emplace_back(v);
 string l;auto start=chrono::steady_clock::now();
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   istringstream L(l);string q;int seed,a,b,c,r;L>>q>>seed>>a>>b>>c>>r;assert(r==33);
   Alg T(33);
   for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={trans(a,2,4),trans(c,5,2),trans(b,4,5)};}
   int s=id++;if(s<lo)continue;if(s>=hi)break;
   ++n;
   for(U v=1;v<32;v++){
      Alg X;for(auto t:T)X.push_back(G[v-1].cut(t));tidy(X);
      int r=X.size();if(r<28||r>32){++C[{r,-1}];continue;}
      int need=4-(32-r)/2,limit=r-need;
      E F;for(auto t:X){F.add(dy(t[0],t[1],8));if(int(F.Q.size())>limit)break;}
      int dim=F.Q.size();++C[{r,dim}];
      if(dim>limit)continue;
      assert(dim>=26);
      std::sort(X.begin(),X.end());if(!seen.insert(X).second)continue;
      assert(exact28(X));++newcharts;
      cout<<"CHART "<<s<<' '<<v<<' '<<r<<'\n';for(auto t:X)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
   }
   if(s%1000==999)cout<<"progress "<<s<<' '<<n<<' '<<newcharts<<' '<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"SUMMARY inputs "<<n<<" exact_eligible "<<newcharts<<endl;
 for(auto [k,v]:C)cout<<k.first<<' '<<k.second<<' '<<v<<endl;
}
