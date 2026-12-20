#include <cstdio>
#include <fstream>
#include <array>
#include <unordered_set>
#include <algorithm>
#include <vector>
#include <cstdint>
#include <map>
#include <string>
using W=uint64_t;
struct T{W a,b,c;bool operator==(const T &s)const{return a==s.a&&b==s.b&&c==s.c;}};
struct hash{size_t operator()(T t)const{return t.a*0x9e3779b97f4a7c15ULL ^ t.b*0x243f6a8885a308d3ULL ^ t.c*0x94d049bb133111ebULL;}};
W map(W x,const std::array<int,63>&m){W y=0;while(x){int i=__builtin_ctzll(x);x^=x&-x;y|=W(1)<<m[i];}return y;}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 std::ifstream in(argv[1]);int n;in>>n;
 for(int k=0;k<n;k++){
  std::string f;int m;in>>f>>m;
  std::vector<T>V(m);std::unordered_set<T,hash>A;
  for(auto&t:V){in>>t.a>>t.b>>t.c;A.insert(t);}
  if(int(A.size())!=m)return 2;
  std::array<int,7>perm={0,1,2,3,4,5,6},bp=perm,inv;
  int bm=-1,bf=-1,it=0;std::map<int,int>hist;
  do{
   for(int i=0;i<7;i++)inv[perm[i]]=i;
   std::array<int,63>u={},v={},w={};
   for(int i=0;i<7;i++)for(int j=0;j<7;j++)u[7*i+j]=7*perm[j]+inv[i];
   for(int i=0;i<7;i++)for(int j=0;j<9;j++){v[9*i+j]=7*j+perm[i];w[7*j+i]=9*inv[i]+j;}
   int q=0,r=0;
   for(T t:V){
    T s={map(t.a,u),map(t.c,w),map(t.b,v)};
    q+=A.count(s);r+=s==t;
   }
   if((q-r)%2)return 3;
   hist[q]++;
   if(q>bm){bm=q;bf=r;bp=perm;}
   ++it;
  }while(std::next_permutation(perm.begin(),perm.end()));
  printf("%s tested %d matched %d fixed %d pairs %d perm",f.c_str(),it,bm,bf,(bm-bf)/2);
  for(int p:bp)printf(" %d",p);
  printf("; histogram");for(auto [x,q]:hist)printf(" %d:%d",x,q);puts("");fflush(stdout);
 }
}
