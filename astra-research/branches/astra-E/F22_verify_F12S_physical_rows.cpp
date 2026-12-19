#include <algorithm>
#include <array>
#include <assert.h>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <span>
#include <string>
#include <utility>
#include <vector>
#include <zlib.h>
using Z=long long;
using V=std::vector<std::pair<int,Z>>;
using J=__int128_t;
struct Term {Z num=0,den=0;std::array<V,3> f;};
struct GZ {
 gzFile f=nullptr; char buf[1<<17]; int pos=0,n=0;
 explicit GZ(const char* x):f(gzopen(x,"rb")){assert(f);}
 ~GZ(){gzclose(f);}
 char next(){if(pos==n){n=gzread(f,buf,sizeof(buf));pos=0;if(n<=0)return 0;}return buf[pos++];}
 Z read(){char c;do c=next();while(c&&c<=32);assert(c);Z s=1,x=0;if(c=='-'){s=-1;c=next();}assert(c>='0'&&c<='9');do{x=10*x+(c-'0');c=next();}while(c>='0'&&c<='9');assert(c<=32);return s*x;}
 std::array<int,4> head(){assert(next()=='F'&&next()=='M'&&next()=='M'&&next()=='Q'&&next()=='1');return {int(read()),int(read()),int(read()),int(read())};}
 Term term(){Term T;T.num=read();T.den=read();assert(T.num&&T.den>0);for(auto& W:T.f){int n=read();assert(n>0);W.reserve(n);for(int i=0;i<n;++i){int u=read();Z x=read();assert(x);W.emplace_back(u,x);}}return T;}
};
int main(int argc,char**argv){
 assert(argc==4);
 GZ e(argv[1]),o(argv[2]),out(argv[3]);
 assert((e.head()==std::array<int,4>{24,24,24,6476}));
 assert((o.head()==std::array<int,4>{24,24,25,6809}));
 assert((out.head()==std::array<int,4>{49,96,84,153610}));
 std::vector<Term> base,odd;for(int i=0;i<6476;++i)base.push_back(e.term());
 for(int i=0;i<6809;++i){auto t=o.term();t.f={std::move(t.f[2]),std::move(t.f[0]),std::move(t.f[1])};odd.push_back(std::move(t));}
 std::array<int,3> q{2,4,7},D{49,96,84};
 std::vector<std::array<std::vector<Z>,3>> M(46);std::vector<Z> weight(46);
 for(int u=0;u<46;++u)for(int j=0;j<3;++j) {
   int k=(j+1)%3;auto&W=M[u][j];W.resize(q[j]*q[k]);for(auto& x:W)if(!(std::cin>>x))return 5;
   if(j==0){auto fi=std::find_if(W.begin(),W.end(),[](Z x){return x!=0;});assert(fi!=W.end());weight[u]=*fi;for(auto&v:W){assert(v%weight[u]==0);v/=weight[u];}}
 }
 std::vector<std::array<int,2>> pairs;std::map<std::vector<Z>,int> done;
 for(int u=0;u<46;++u){auto[itm,f]=done.emplace(M[u][0],pairs.size());if(f)pairs.push_back({u,-1});else{assert(pairs[itm->second][1]==-1);pairs[itm->second][1]=u;}}
 assert(pairs.size()==23);
 int wide=0,nrow=0;std::array<Z,3> nonz{};
 for(auto [u,v]:pairs){
   assert(v>=0);std::array<int,2> group={u,v},extent={24,24};
   int A=24;bool high=false;for(int w=0;w<q[1];++w)high|=M[u][0][w]!=0;
   for(int g=0;g<2;++g){
      bool any=false;for(int i=0;i<q[2];++i)any|=M[group[g]][2][i*q[0]]!=0;
      if(any&&high)extent[g]=A=25;
   }
   wide+=A==25;
   std::array<int,3>K{A,24,24};
   auto left_width=[](int x){return x?24:25;};auto left_start=[](int x){return x?25:0;};
   std::array<std::vector<V>,3> map;
   for(int leg=0;leg<3;++leg){
     int k=(leg+1)%3;map[leg].resize(K[leg]*K[k]);
     for(int x=0;x<K[leg];++x)for(int y=0;y<K[k];++y){
       int g=0,X=x,Y=y;
       if(leg==1)g=Y/12,Y%=12;
       if(leg==2)g=X/12,X%=12;
       auto& Z0=map[leg][x*K[k]+y];
       if(leg==2&&Y>=extent[g])continue;
       for(int i=0;i<q[leg];++i)for(int j=0;j<q[k];++j){
         Z z=M[group[g]][leg][i*q[k]+j];if(!z)continue;
         int a=i*(leg==1?24:12)+X,b=j*(k==1?24:12)+Y;
         if(leg==0){if(X>=left_width(i))continue;a=left_start(i)+X;}
         if(k==0){if(Y>=left_width(j))continue;b=left_start(j)+Y;z*=weight[group[g]];}
         Z0.emplace_back(a*D[k]+b,z);
       }
     }
   }
   auto&S=A==25?odd:base;
   std::array<std::vector<Z>,3> value;
   for(int j=0;j<3;++j)value[j].resize(D[j]*D[(j+1)%3]);
   for(auto&T:S){
     auto H=out.term();J num=T.num;int row=++nrow;
     for(int j=0;j<3;++j){
       std::vector<int> touched;
       for(auto [i,z]:T.f[j])for(auto[k,a]:map[j][i]){
          if(!value[j][k])touched.push_back(k);
          value[j][k]+=z*a;
       }
       std::sort(touched.begin(),touched.end());
       touched.erase(std::unique(touched.begin(),touched.end()),touched.end());
       Z d=0;V S0;
       for(int k:touched){Z z=value[j][k];value[j][k]=0;if(z){d=std::gcd(d,z);S0.emplace_back(k,z);}}
       assert(d>0);num*=d;for(auto &[i,z]:S0)z/=d;
       if(S0!=H.f[j]){std::cerr<<"sparse factor mismatch at row "<<row<<" leg "<<j<<std::endl;return 6;}
       nonz[j]+=S0.size();
     }
     if(num*H.den!=(J)H.num*T.den){std::cerr<<"weight mismatch at row "<<row<<std::endl;return 7;}
   }
 }
 assert(wide==14&&nrow==153610&&!out.next());
 std::cout<<"{\"products_replayed_exactly\":"<<nrow<<",\"outer_bundles\":"<<pairs.size()<<",\"wide\":"<<wide
           <<",\"factor_nonzeros\":["<<nonz[0]<<","<<nonz[1]<<","<<nonz[2]<<"],\"mismatches\":0}\n";
}
