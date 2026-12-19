#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using P=uint32_t;using I=int64_t;using V=array<I,4>;
constexpr int M=36;
using Ex=array<int,6>;
struct Table{vector<Ex>lhs,rhs;};
static I det2(I a,I b,I c,I d){return a*d-b*c;}
I det3(V a,V b,V c){return a[0]*det2(b[1],b[2],c[1],c[2])-a[1]*det2(b[0],b[2],c[0],c[2])+a[2]*det2(b[0],b[1],c[0],c[1]);}
I safe_update(I x,I q,I v){__int128 z=__int128(x)-__int128(q)*v;assert(z>=-(I(1)<<62)&&z<=(I(1)<<62));return I(z);}
vector<V> hnf(vector<V> a,int k){
   int r=0;
   for(int j=0;j<k;j++){
      int p=r;while(p<int(a.size())&&!a[p][j])p++;
      if(p==int(a.size()))continue;
      swap(a[r],a[p]);
      for(int i=r+1;i<int(a.size());i++)while(a[i][j]){
         I q=a[r][j]/a[i][j];for(int c=j;c<k;c++)a[r][c]=safe_update(a[r][c],q,a[i][c]);swap(a[r],a[i]);
      }
      if(a[r][j]<0)for(int c=j;c<k;c++)a[r][c]=-a[r][c];
      for(int i=0;i<r;i++){I q=a[i][j]/a[r][j];if(a[i][j]%a[r][j]<0)--q;
        for(int c=j;c<k;c++)a[i][c]=safe_update(a[i][c],q,a[r][c]);}
      r++;
   }
   a.resize(r);return a;
}
int main(int argc,char**argv){
 if(argc<3)return 2;ifstream in(argv[1]);int n,q;in>>n>>q;assert(n==283&&q>=11&&q<=31);int k=stoi(argv[2]);assert(1<=k&&k<=4);
 vector<vector<int>> W(n,vector<int>(63)),H(n,vector<int>(q));vector<vector<int>> Hr(q,vector<int>(n)),Wr(63,vector<int>(n));
 for(int i=0;i<n;i++){for(int z=0;z<63;z++){in>>W[i][z];Wr[z][i]=W[i][z];assert(abs(W[i][z])<=1);}
  for(int z=0;z<q;z++){in>>H[i][z];Hr[z][i]=H[i][z];assert(abs(H[i][z])<=20);}}
 auto rows=[&](const vector<vector<int>>&X,array<int,4>s,P del){
   vector<V>a;for(int z=0;z<int(X.size());z++)if(z>=32||!((del>>z)&1)){V v{};for(int t=0;t<k;t++)v[t]=X[z][s[t]];a.push_back(v);}
   return a;
 };
 mt19937 gen(730119);vector<array<int,4>> anchors;
 vector<int> baserows(q);iota(baserows.begin(),baserows.end(),0);
 for(int j=0;j<M;j++){shuffle(baserows.begin(),baserows.end(),gen);array<int,4> r;copy_n(baserows.begin(),4,r.begin());sort(r.begin(),r.begin()+k);anchors.push_back(r);}
 vector<Table> F;
 if(k==4){F.resize(M);
  for(int t=0;t<M;t++){auto&b=F[t];b.lhs.resize(n*n);b.rhs.resize(n*n);
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){Ex a;int z=0;
    for(int u=0;u<4;u++)for(int v=u+1;v<4;v++){int x=anchors[t][u],y=anchors[t][v];a[z++]=det2(H[i][x],H[i][y],H[j][x],H[j][y]);}
    b.lhs[i*n+j]=a;for(int z=0;z<6;z++)b.rhs[i*n+j][z]=(z==1||z==4?-1:1)*a[5-z];}
  }
 }
 vector<P> ds;
 for(int a=0;a<q;a++){
   if(k==3){ds.push_back(P(1)<<a);}
   else if(k<3){for(int b=a+1;b<q;b++){
     if(k==2){ds.push_back((P(1)<<a)|(P(1)<<b));}
     else{for(int c=b+1;c<q;c++)ds.push_back((P(1)<<a)|(P(1)<<b)|(P(1)<<c));}
   }}
 }
 if(k==4)ds={0};vector<P> am;for(auto rr:anchors){P z=0;for(int t=0;t<k;t++)z|=P(1)<<rr[t];am.push_back(z);}
 uint64_t subsets=0,cert=0,slow=0,bad=0,rawshort=0;
 auto verify=[&](array<int,4>s){
  subsets++;
  vector<V> raw;bool rawmade=false;
  auto fallback=[&](P del){
   slow++;if(!rawmade){raw=hnf(rows(Wr,s,0),k);rawmade=true;rawshort+=(int(raw.size())<k);}
   auto h=hnf(rows(Hr,s,del),k);
   if(h!=raw){bad++;if(bad<=8){cout<<"FAIL "<<k<<" subset";for(int t=0;t<k;t++)cout<<" "<<s[t];cout<<" del "<<del<<" actual-rank "<<h.size()<<" raw-rank "<<raw.size()<<endl;}}
  };
  if(k==4){
   int c=0;
   for(int a=0;a<M;a++){auto &u=F[a].lhs[s[0]*n+s[1]], &v=F[a].rhs[s[2]*n+s[3]];int d=0;
    for(int j=0;j<6;j++)d+=u[j]*v[j];if(d)c=gcd(c,abs(d));if(c==1){cert++;return;}}
   fallback(0);return;
  }
  if(k==1){
   for(P del:ds){int t=0;for(int j=0;j<q;j++)if(!((del>>j)&1)){t=gcd(t,abs(H[s[0]][j]));if(t==1)break;}
   if(t!=1)fallback(del);else cert++;}
   return;
  }
  if(k==3){
   array<int,32> g{};P todo=(P(1)<<q)-1;
   for(int a=0;a<M&&todo;a++){
    const auto &r=anchors[a];
    int v=abs(det3({H[s[0]][r[0]],H[s[1]][r[0]],H[s[2]][r[0]],0},{H[s[0]][r[1]],H[s[1]][r[1]],H[s[2]][r[1]],0},{H[s[0]][r[2]],H[s[1]][r[2]],H[s[2]][r[2]],0}));if(!v)continue;
    P rest=todo&~am[a];while(rest){int j=__builtin_ctz(rest);rest&=rest-1;
      g[j]=gcd(g[j],v);if(g[j]==1){todo&=~(P(1)<<j);cert++;}}
   }
   while(todo){int j=__builtin_ctz(todo);todo&=todo-1;fallback(P(1)<<j);}
   return;
  }
  array<int,M> mm{};
  for(int a=0;a<M;a++){int u=anchors[a][0],v=anchors[a][1];mm[a]=abs(det2(H[s[0]][u],H[s[1]][u],H[s[0]][v],H[s[1]][v]));}
  for(P del:ds){int g=0;for(int a=0;a<M;a++)if(!(am[a]&del)&&mm[a]){g=gcd(g,mm[a]);if(g==1)break;}
  if(g!=1)fallback(del);else cert++;}
 };
 int end=argc>4?min(n,stoi(argv[4])):n,start=argc>3?stoi(argv[3]):0;
 for(int i=start;i<end;i++){
   if(k==1)verify({i,0,0,0});
   if(k>=2)for(int j=i+1;j<n;j++){
      if(k==2)verify({i,j,0,0});
      if(k>=3)for(int a=j+1;a<n;a++){
        if(k==3)verify({i,j,a,0});
        if(k==4)for(int b=a+1;b<n;b++)verify({i,j,a,b});}}
   if((i%40)==39)cerr<<k<<" through "<<i<<" subsets "<<subsets<<" fast "<<cert<<" hnf "<<slow<<" bad "<<bad<<endl;
 }
 cout<<"K "<<k<<" from "<<start<<" through "<<end<<" subsets "<<subsets<<" deletion-sets "<<ds.size()<<" gcd-one "<<cert<<" HNF "<<slow<<" raw-dependent "<<rawshort<<" violations "<<bad<<endl;
 return bad!=0;
}
