#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
struct Key{uint32_t a,b,c;bool operator==(const Key&o)const{return a==o.a&&b==o.b&&c==o.c;}};
struct Hash{size_t operator()(const Key& k)const{uint64_t t=k.a*0x9e3779b97f4a7c15ULL+k.b*0x94d049bb133111ebULL+k.c*0x253a0e61ce4be525ULL;t^=t>>30;t*=0xbf58476d1ce4e5b9ULL;return t^(t>>31);}};
struct Num{long long a,b;};
static Num operator+(Num x,Num y){return {x.a+y.a,x.b+y.b};}
static bool operator<(Num x,Num y){
  long long a=x.a-y.a,b=x.b-y.b;
  if(a<0&&b<=0)return true;
  if(a>=0&&b>=0)return false;
  __int128 aa=(__int128)a*a,bb=(__int128)1345*b*b;
  return a<0?aa>bb:aa<bb;
}
static bool operator==(Num x,Num y){return x.a==y.a&&x.b==y.b;}
static ostream& operator<<(ostream& o,Num x){return o<<x.a<<","<<x.b;}
struct Ans{Num c;int i;};
using Term=array<int,3>;
static uint32_t L[3][24][24][16];
static vector<vector<Term>> T;
static Num W[8];
int main(int argc,char**argv){
 int q=argc>1?atoi(argv[1]):0, allin=argc>2?atoi(argv[2]):1;
 ifstream in("F592_TEMPLATE_INPUT.txt");int nt,no;in>>nt>>no;
 vector<int> outer(no);for(int &x:outer)in>>x;
 T.resize(nt);for(auto&t:T){int k;in>>k;t.resize(k);for(auto&r:t)for(int &x:r)in>>x;}
 if(argc>3&&atoi(argv[3])){outer.resize(nt);for(int i=0;i<nt;i++)outer[i]=i;}
 vector<array<int,4>> perms; array<int,4> P{0,1,2,3};do{perms.push_back(P);}while(next_permutation(P.begin(),P.end()));
 Num key[4]={{3060,0},{-595,85},{-950,74},{750,6}};
 Num target[4]={{68850,1530},{43775,1615},{28390,1190},{20910,510}};
 for(int i=0;i<8;i++)W[i]=key[__builtin_popcount(i)];
 Num threshold=target[__builtin_popcount(q)];
 int mark[3]={0,2,3};
 for(int g=0;g<3;g++)for(int x=0;x<24;x++)for(int y=0;y<24;y++)for(int om=1;om<16;om++){
    int codes[4]={};
    for(int k=0;k<4;k++)for(int j=0;j<4;j++) if(om>>j&1){
      int a=perms[x][2*(j>>1)+(k>>1)],b=perms[y][2*(j&1)+(k&1)];
      bool f0=2*(a>>1)+(b>>1)==mark[g],f1=2*(a&1)+(b&1)==mark[g];
      if(f0&&((q>>(2-g)&1)||f1))continue;
      codes[k]|=f1?1:2;
    }
    uint32_t packed=0;
    for(int im=1;im<16;im++){
      int out=0;for(int k=0;k<4;k++)if(im>>k&1)out|=codes[k];
      packed|=uint32_t(out==0?0:out==1?1:2)<<(2*im);
    }
    L[g][x][y][om]=packed;
 }
 unordered_map<Key,Ans,Hash> C;C.reserve(300000);
 auto price=[&](Key k){
   auto r=C.find(k);if(r!=C.end())return r->second;
   Ans best{{1000000000,0},-1};
   for(int ii=0;ii<(allin?nt:no);ii++){
     int i=allin?ii:outer[ii];
     Num tot{0,0};
     for(auto&row:T[i]){
       int a=(k.a>>(2*row[0]))&3,b=(k.b>>(2*row[1]))&3,c=(k.c>>(2*row[2]))&3;
       if(a&&b&&c)tot=tot+W[4*(a==1)+2*(b==1)+(c==1)];
     }
     if(tot<best.c)best={tot,i};
   }
   C.emplace(k,best);return best;
 };
 Num best{1000000000,0};int cnt=0,improve=0,equal=0;
 for(int x=0;x<24;x++)for(int y=0;y<24;y++)for(int z=0;z<24;z++)for(int t:outer){
   Num sum{0,0}; vector<int> children;
   for(auto&r:T[t]){
      auto b=price({L[0][x][y][r[0]],L[1][y][z][r[1]],L[2][z][x][r[2]]});
      sum=sum+b.c;children.push_back(b.i);
   }
   cnt++;
   if(sum<threshold)improve++; if(sum==threshold)equal++;
   if(sum<best){
      best=sum;
      cout.precision(16);cout<<"q "<<q<<" improved "<<best<<" perm "<<x<<" "<<y<<" "<<z<<" outer "<<t<<" child ";
      for(int c:children)cout<<c<<" ";cout<<endl;
   }
 }
 cout<<"q "<<q<<" count "<<cnt<<" cache "<<C.size()<<" improvements "<<improve<<" best "<<best<<" equal "<<equal<<" threshold "<<threshold<<endl;
}
