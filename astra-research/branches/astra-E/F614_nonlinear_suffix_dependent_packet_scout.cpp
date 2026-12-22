#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
struct Key{uint64_t a,b,c;bool operator==(const Key&o)const{return a==o.a&&b==o.b&&c==o.c;}};
struct Hash{size_t operator()(const Key& k)const{uint64_t t=k.a*0x9e3779b97f4a7c15ULL+k.b*0x94d049bb133111ebULL+k.c*0x253a0e61ce4be525ULL;t^=t>>30;t*=0xbf58476d1ce4e5b9ULL;return t^(t>>31);}};
struct Num{long long a,b;};
Num operator+(Num x,Num y){return{x.a+y.a,x.b+y.b};}
bool operator<(Num x,Num y){long long a=x.a-y.a,b=x.b-y.b;if(a<0&&b<=0)return true;if(a>=0&&b>=0)return false;__int128 aa=(__int128)a*a,bb=(__int128)11*b*b;return a<0?aa>bb:aa<bb;}
bool operator==(Num x,Num y){return x.a==y.a&&x.b==y.b;}
ostream& operator<<(ostream& o,Num x){return o<<x.a<<","<<x.b;}
struct Ans{Num c;int i;};
using Term=array<int,3>;
static uint64_t L[3][144][144][16];
static vector<vector<Term>> T;
static Num W[4096];
static bool alive[4096],has[4096];
int main(int argc,char**argv){
 int q=argc>1?atoi(argv[1]):0, allin=argc>2?atoi(argv[2]):1;
 ifstream in("F592_TEMPLATE_INPUT.txt");int nt,no;in>>nt>>no;
 vector<int> outer(no);for(int &x:outer)in>>x;
 T.resize(nt);for(auto&t:T){int k;in>>k;t.resize(k);for(auto&r:t)for(int &x:r)in>>x;}
 if(argc>3&&atoi(argv[3])){outer.resize(nt);for(int i=0;i<nt;i++)outer[i]=i;}
 ifstream ww("F605_LOOKAHEAD_WEIGHTS_INTEGER.tsv");long long scale;ww>>scale;
 int s;long long a,b;while(ww>>s>>a>>b){W[s]={a,b};has[s]=true;}
 for(int id=0;id<4096;id++){
   int a=id>>8,b=id>>4&15,c=id&15;
   for(int i=0;i<2;i++)for(int k=0;k<2;k++)for(int j=0;j<2;j++)
      if((a>>(2*i+k)&1)&&(b>>(2*k+j)&1)&&(c>>(2*j+i)&1))alive[id]=true;
 }
 vector<array<int,4>> zero,one,allp;
 array<int,4> P{0,1,2,3};do{allp.push_back(P);}while(next_permutation(P.begin(),P.end()));
 for(const auto&A:allp) if(A[0]==0)for(const auto&B:allp){zero.push_back(A);one.push_back(B);}
 if(zero.size()!=144)return 2;
 int mark[3]={0,2,3},P0[3];for(int i=0;i<3;i++)P0[i]=15^((q>>(2-i)&1)?1<<mark[i]:0);
 int root=(P0[0]<<8)|(P0[1]<<4)|P0[2]; Num threshold{20*W[root].a+66*W[root].b,6*W[root].a+20*W[root].b};
 for(int g=0;g<3;g++)for(int x=0;x<144;x++)for(int y=0;y<144;y++)for(int om=1;om<16;om++){
    int codes[4]={};
    for(int k=0;k<4;k++)for(int j=0;j<4;j++) if(om>>j&1)for(int b2=0;b2<4;b2++){
      int a=((b2>>1)?one:zero)[x][2*(j>>1)+(k>>1)];
      int b=((b2&1)?one:zero)[y][2*(j&1)+(k&1)];
      int b0=2*(a>>1)+(b>>1),b1=2*(a&1)+(b&1);
      if(!(P0[g]>>b0&1))continue;
      if(b1==mark[g]&&(b0==mark[g]||b2==mark[g]))continue;
      codes[k]|=1<<b2;
    }
    uint64_t pack=0;
    for(int im=1;im<16;im++){
      int out=0;for(int k=0;k<4;k++)if(im>>k&1)out|=codes[k];
      pack|=uint64_t(out)<<(4*im);
    }
    L[g][x][y][om]=pack;
 }
 unordered_map<Key,Ans,Hash> C;C.reserve(300000);
 uint64_t unknown=0;
 auto price=[&](Key k){
   auto r=C.find(k);if(r!=C.end())return r->second;
   Ans best{{1000000000,0},-1};
   for(int ii=0;ii<(allin?nt:no);ii++){
     int i=allin?ii:outer[ii];
     Num tot{0,0};
     for(auto&row:T[i]){
       int a=(k.a>>(4*row[0]))&15,b=(k.b>>(4*row[1]))&15,c=(k.c>>(4*row[2]))&15;
       int id=(a<<8)|(b<<4)|c;
       if(alive[id]){
          if(!has[id]){unknown++; tot=tot+Num{10000000,0};}
          else tot=tot+W[id];
       }
     }
     if(tot<best.c)best={tot,i};
   }
   C.emplace(k,best);return best;
 };
 Num best{1000000000,0};int cnt=0,under=0;
 vector<array<int,3>> choices;set<array<int,3>> seen;
 auto add=[&](int x,int y,int z){array<int,3> k{x,y,z};if(seen.insert(k).second)choices.push_back(k);};
 for(int x=0;x<144;x++)for(int y=0;y<144;y++){add(x,x,y);add(x,y,x);add(y,x,x);}
 mt19937 gen(61426+q);
 int N=argc>4?atoi(argv[4]):40000;
 for(int k=0;k<N;k++)add(gen()%144,gen()%144,gen()%144);
 for(auto [x,y,z]:choices)for(int t:outer){
   Num sum{0,0}; vector<int> children;
   for(auto&r:T[t]){
      auto b=price({L[0][x][y][r[0]],L[1][y][z][r[1]],L[2][z][x][r[2]]});
      sum=sum+b.c;children.push_back(b.i);
   }
   cnt++;
   if(sum<threshold)under++;
   if(sum<best){
      best=sum;
      cout<<"q "<<q<<" improved "<<best<<" perm "<<x<<" "<<y<<" "<<z<<" outer "<<t<<" child ";
      for(int c:children)cout<<c<<" ";cout<<endl;
   }
 }
 cout<<"q "<<q<<" count "<<cnt<<" cache "<<C.size()<<" below_threshold "<<under<<" best "<<best<<" threshold "<<threshold<<" unknown "<<unknown<<endl;
}
