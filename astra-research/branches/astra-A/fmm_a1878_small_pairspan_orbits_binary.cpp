#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using U=uint32_t;
struct B {
 std::array<int,9> p{};int d=0;
 int red(int w)const{for(int j=8;j>=0;j--)if((w>>j&1)&&p[j])w^=p[j];return w;}
 void add(int w){w=red(w);if(w){p[31-__builtin_clz(w)]=w;++d;}}
};
U key(int a,int b,int c){
 std::array<int,7> L={a,b,c,a^b,a^c,b^c,a^b^c};
 std::sort(L.begin(),L.end());a=L[0];b=L[1];
 for(int w:L)if(w!=a&&w!=b&&w!=(a^b)){c=w;break;}
 return a|(b<<9)|(c<<18);
}
std::array<int,3> un(U x){return {int(x&511),int(x>>9&511),int(x>>18&511)};}
std::array<std::array<int,512>,6> A;
void init(){
 for(int g=0;g<6;g++)for(int x=0;x<512;x++){
  int y=0;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){
    int u=i,v=j,z=x>>(3*i+j)&1;
    if(g<2){int p=g;if(i==p)u=p+1;else if(i==p+1)u=p;}
    else if(g==2){if(i==1)z^=x>>j&1;}
    else if(g<5){int p=g-3;if(j==p)v=p+1;else if(j==p+1)v=p;}
    else {if(j==1)z^=x>>(3*i)&1;}
    y|=z<<(3*u+v);
  }
  A[g][x]=y;
 }
}
int low(U code){
 auto T=un(code);
 B W;for(int x:T)W.add(x);
 std::array<std::vector<int>,512> D;
 std::vector<int>C;
 for(int u=1;u<=7;u++)for(int v=1;v<=7;v++){
  int r=0;for(int j=0;j<3;j++)if(v>>j&1)r|=u<<(3*j);
  int q=W.red(r);
  if(D[q].empty()&&q)C.push_back(q);
  D[q].push_back(r);
 }
 B native;for(int w:D[0])native.add(w);
 if(native.d==3)return 3;
 for(int a:C){auto b=native;for(int v:D[a])b.add(v);if(b.d==4)return 4;}
 for(int a:C)for(int b:C)if(a<b){auto f=native;for(int w:D[a])f.add(w);for(int w:D[b])f.add(w);for(int w:D[a^b])f.add(w);if(f.d==5)return 5;}
 return 6;
}
int main(){
 init();std::unordered_set<U> seen;seen.reserve(900000);
 int n=0,orbs=0;std::array<int,7> rs{};
 for(int a=1;a<512;a++)for(int b=a+1;b<512;b++){
  if((a^b)<b)continue;
  for(int c=b+1;c<512;c++){
   if((a^c)<c||(b^c)<c||(a^b^c)<c)continue;
   U w=key(a,b,c);
   if(seen.count(w))continue;
   std::vector<U>Q{w};seen.insert(w);orbs++;
   for(size_t h=0;h<Q.size();h++){
    auto p=un(Q[h]);
    for(auto M:A){
     U w0=key(M[p[0]],M[p[1]],M[p[2]]);
     if(seen.insert(w0).second)Q.push_back(w0);
    }
   }
   int r=low(w);rs[r]++;n+=Q.size();
   std::printf("orbit %d ranksmall %d size %zu rep %d %d %d\n",orbs,r,Q.size(),a,b,c);
  }
 }
 std::printf("complete %d %d rank3 %d rank4 %d rank5 %d rankAtLeast6 %d\n",n,orbs,rs[3],rs[4],rs[5],rs[6]);
}
