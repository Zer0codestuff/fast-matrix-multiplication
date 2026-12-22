#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <array>
#include <vector>
#include <map>
#include <chrono>
#include <algorithm>
#include <cassert>
typedef uint32_t U;
struct row {U a=0,b=0; row operator-()const{return {b,a};}
    row operator+(row x)const{U c=~(a|b),d=~(x.a|x.b);return {(a&d)|(c&x.a)|(b&x.b),(b&d)|(c&x.b)|(a&x.a)};}
    row operator<<(int n)const{return {a<<n,b<<n};}
};
constexpr int F=6561; row P[F][8];
int base[8]={1,3,9,27,81,243,729,2187};
std::array<uint64_t,25> hist{},h0{};
std::map<int,int> pp;
bool dump=false; long long state=0;
int rk(int x,int y,int z,int want=24){
   row r[24];int p=0;U m=0;
   for(int i=0;i<24;i++){
      int j=i%8;
      row w=i<8?(P[x][j]<<8)+(-P[y][j]):
               i<16?(P[x][j]<<16)+(-P[z][j]):
                     (P[y][j]<<16)+((-P[z][j])<<8);
      while(U v=w.a|w.b){
        int l=__builtin_ctz(v);
        U b=1u<<l;
        if(!(m&b)){if(w.b&b)w=-w;r[l]=w;m|=b;if(++p>want)return p;break;}
        w=w+((w.a&b)?-r[l]:r[l]);
      }
   }
   return p;
}
void runprod(const std::vector<int>&X,const std::vector<int>&Y,const std::vector<int>&Z){
  for(int x:X)for(int y:Y)for(int z:Z){
      int t=rk(x,y,z);
      ++hist[t];
      if(t<=20){if(dump)printf("%d %d %d %d\n",x,y,z,t);}
  }
}
std::vector<int> choose(int i,int p,int q,int r){
 std::vector<int> o={base[i]};
 for(int k=i+1;k<8;k++)if(k!=p&&k!=q&&k!=r){
      size_t s=o.size();for(size_t j=0;j<s;j++){o.push_back(o[j]+base[k]);o.push_back(o[j]+2*base[k]);}
 }
 return o;
}
int main(int argc,char**argv){
   dump=argc>1;
   int t[8][8][8];for(auto&p:t)for(auto&q:p)for(auto&v:q)assert(scanf("%d",&v)==1);
   for(int k=0;k<F;k++){
      int c[8],s=k;for(int i=0;i<8;i++){c[i]=s%3;s/=3;}
      for(int i=0;i<8;i++)for(int j=0;j<8;j++){
          int v=0;for(int l=0;l<8;l++)v+=c[l]*t[l][i][j];
          if(v%3==1)P[k][i].a|=1u<<j;
          if(v%3==2)P[k][i].b|=1u<<j;
      }
   }
   for(int p=0;p<8;p++) for(int q=p+1;q<8;q++) for(int r=q+1;r<8;r++){
     auto X=choose(p,p,q,r),Y=choose(q,p,q,r),Z=choose(r,p,q,r);
     runprod(X,Y,Z);
     if(!dump){fprintf(stderr,"pivot %d %d %d:",p,q,r);for(int i=0;i<=24;i++)if(hist[i]!=h0[i])fprintf(stderr," %d:%llu",i,(unsigned long long)(hist[i]-h0[i]));fprintf(stderr,"\n");h0=hist;}
   }
   fprintf(stderr,"TOT:");for(int i=0;i<=24;i++)if(hist[i])fprintf(stderr," %d:%llu",i,(unsigned long long)hist[i]);fprintf(stderr,"\n");
}
