#define D161_LIBRARY
#include "binary425_D161_near_residual_pairspan_recovery.cpp"
struct Gauge {
 array<U,5> g{};array<U,32> inv{};array<U,32> trans{};
 Gauge(U v){
  E tmp;int r=0;
  for(U x=1;x<32;x++)if(!__builtin_parity(v&x)){
    V p;p.a[0]=x;B y=0;if(!tmp.solve(p,y)){tmp.add(p);g[r++]=x;}
  }
  assert(r==4);g[4]=U(1)<<low(v);
  for(U x=0;x<32;x++){
    U p=0,q=0;for(int j=0;j<5;j++)if((x>>j)&1)p^=g[j];inv[p]=x;
    for(int j=0;j<5;j++)q|=U(__builtin_parity(g[j]&x))<<j;trans[x]=q;
  }
 }
 T cut(T t)const {
   U b=0,c=0;
   for(int j=0;j<2;j++)b|=(trans[(t[1]>>(5*j))&31]&15)<<(4*j);
   for(int i=0;i<4;i++){U v=0;for(int k=0;k<5;k++)v|=((t[2]>>(4*k+i))&1)<<k;
     U h=inv[v]&15;for(int j=0;j<4;j++)c|=((h>>j)&1)<<(4*j+i);}
   return {t[0],b,c};
 }
};
bool exact28(const Alg & A){
 vector<V>Z(16);
 for(int i=0;i<4;i++)for(int j=0;j<2;j++)for(int k=0;k<4;k++)Z[4*k+i].set((2*i+j)*8+4*j+k);
 for(auto t:A)for(U s=t[2];s;s&=s-1)Z[low(s)].add(dy(t[0],t[1],8));
 for(auto q:Z)if(q.hi()>=0)return false;return true;
}
#ifndef D181_LIBRARY
int main(int argc,char **argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==33);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]);set<Alg> seen;map<pair<int,int>,int>C;int found=0;
 vector<Gauge>G;for(U v=1;v<32;v++)G.emplace_back(v);
 for(int s=lo;s<min(hi,n);s++)for(U v=1;v<32;v++){
    Alg X;for(T t:S[s])X.push_back(G[v-1].cut(t));tidy(X);
    if(X.size()<28||X.size()>32){++C[{X.size(),-1}];continue;}
    E P;for(auto t:X)P.add(dy(t[0],t[1],8));
    int dim=P.Q.size();++C[{X.size(),dim}];
    assert(dim>=26);
    int need=4-(32-int(X.size()))/2; if(int(X.size())-dim<need)continue;
    std::sort(X.begin(),X.end());if(!seen.insert(X).second)continue;
    assert(exact28(X));++found;
    cout<<"CHART "<<s<<' '<<v<<' '<<X.size()<<endl;
    for(auto t:X)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
 }
 cout<<"SUMMARY charts "<<found<<endl;
 for(auto [k,v]:C)cout<<k.first<<' '<<k.second<<' '<<v<<endl;
}
#endif
