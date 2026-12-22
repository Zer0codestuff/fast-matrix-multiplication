#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <tuple>
typedef uint64_t U;
struct P { U a=0,b=0; 
 P operator+(P x) const {U d=~(a|b),e=~(x.a|x.b);return {(a&e)|(d&x.a)|(b&x.b),(b&e)|(d&x.b)|(a&x.a)};}
 P operator-()const{return {b,a};}
 bool operator==(const P&q)const{return a==q.a&&b==q.b;}
};
uint64_t mash(uint64_t x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
struct Hash{std::size_t operator()(const P&x)const{return mash(x.a)^mash(x.b+0xbb3214);}};
constexpr int vec[4][2]={{1,0},{1,1},{1,2},{0,1}};
int seq[256][4];
int row[256][256][4][4];
bool good[256][256];
int names=0;
void seed(){
 for(int a=0;a<256;a++)for(int k=0;k<4;k++)seq[a][k]=(a>>(2*k))&3;
 for(int a=0;a<256;a++)for(int b=0;b<256;b++){
    int A[4][8]={};
    for(int k=0;k<4;k++){
       for(int x=0;x<2;x++)for(int y=0;y<2;y++)A[k][2*x+y]=vec[seq[a][k]][x]*vec[seq[b][k]][y]%3;
       A[k][4+k]=1;
    }
    bool okay=true;
    for(int j=0;j<4;j++){
       int i=j;while(i<4&&!A[i][j])i++;
       if(i==4){okay=false;break;}
       for(int k=0;k<8;k++)std::swap(A[i][k],A[j][k]);
       if(A[j][j]==2)for(int k=0;k<8;k++)A[j][k]=2*A[j][k]%3;
       for(int h=0;h<4;h++)if(h!=j&&A[h][j]){
          int c=3-A[h][j];
          for(int k=0;k<8;k++)A[h][k]=(A[h][k]+c*A[j][k])%3;
       }
    }
    if(!okay)continue;
    good[a][b]=true;
    for(int k=0;k<4;k++)for(int i=0;i<4;i++)row[a][b][k][i]=A[i][4+k]; // inverse of dyad rows, kth column dual factor
 }
}
template<class F> void run(F f,bool single){
 for(int a=0;a<256;a++){
   if(!std::is_sorted(seq[a],seq[a]+4))continue;
   for(int b=0;b<256;b++)if(good[a][b])for(int c=0;c<256;c++)if(good[b][c]&&good[a][c]){
      bool ok=true;
      for(int k=1;k<4;k++)if(seq[a][k-1]==seq[a][k]&&std::pair(seq[b][k-1],seq[c][k-1])>std::pair(seq[b][k],seq[c][k]))ok=false;
      if(!ok)continue;
      P S[4];
      for(int h=0;h<4;h++){
         int l=0;
         for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++,l++){
            int q=row[b][c][h][i]*row[a][c][h][j]*row[a][b][h][k]%3;
            if(q==1)S[h].a|=(1ull<<l);
            if(q==2)S[h].b|=(1ull<<l);
         }
      }
      for(int signs=0;signs<(single?1:16);signs++){
         P q;
         for(int h=0;h<4;h++)q=q+((signs>>h&1)?-S[h]:S[h]);
         f(q,a|(b<<8)|(c<<16)|(signs<<24));
      }
   }
 }
}
int main(int argc,char**argv){
   bool single=argc>1&&argv[1][0]=='s';
   bool multi=argc>2;
   int size=1;if(multi)assert(scanf("%d",&size)==1);
   std::vector<P> T(size);
   for(auto &target:T)for(int i=0;i<64;i++){int v;assert(scanf("%d",&v)==1);if(v==1)target.a|=1ull<<i;if(v==2)target.b|=1ull<<i;}
   seed();
   std::unordered_map<P,int,Hash> table;table.reserve(2000000);
   long long ct=0;
   run([&](P x,int c){table.emplace(x,c);ct++;},single);
   fprintf(stderr,"tested %lld, unique %zu\n",ct,table.size());
   for(int ti=0;ti<size;ti++){int hits=0;const P &target=T[ti];
   for(auto [x,c]:table){
      P y=target+(-x);
      auto A=table.find(y);
      if(A!=table.end()){
         if(c<=A->second){
           auto get=[](int x){return std::tuple(x&255,(x>>8)&255,(x>>16)&255,(x>>24)&15);};
           auto [a,b,e,f]=get(c);auto [g,h,i,j]=get(A->second);
           if(hits<24)printf("%d %d %d %d %d %d %d %d %d\n",ti,a,b,e,f,g,h,i,j);
           hits++;
         }
      }
   }
   fprintf(stderr,"hits %d %d\n",ti,hits);}
}
