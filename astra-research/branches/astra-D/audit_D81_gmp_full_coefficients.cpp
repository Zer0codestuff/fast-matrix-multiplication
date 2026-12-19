#include <gmpxx.h>
#include <zlib.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <cstdlib>
using namespace std;
struct T {mpz_class wn,wd,w;array<vector<pair<unsigned,mpz_class>>,3>A;};
bool gzline(gzFile f,string& v){v.clear();char b[1<<16];while(gzgets(f,b,sizeof(b))){v+=b;if(!v.empty()&&v.back()=='\n')return true;}return !v.empty();}
void run(char*path){
 gzFile f=gzopen(path,"rb");if(!f)throw runtime_error("open");string l,v;unsigned a,b,c,n;
 if(!gzline(f,l))throw runtime_error("header");istringstream h(l);h>>v>>a>>b>>c>>n;if(v!="FMMQ1"||!a||!b||!c||!n)throw runtime_error("header");
 unsigned D[3]={a*b,b*c,c*a};vector<T> W(n);mpz_class den=1,only=0;
 for(unsigned i=0;i<n;i++){
   if(!gzline(f,l))throw runtime_error("truncated");istringstream r(l);auto&t=W[i];
   if(!(r>>t.wn>>t.wd)||t.wd<=0||t.wn==0)throw runtime_error("weight");
   mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),t.wd.get_mpz_t());
   for(int j=0;j<3;j++){
       unsigned c;int prev=-1;if(!(r>>c)||!c||c>D[j])throw runtime_error("factor length");
       for(unsigned k=0;k<c;k++){unsigned p;mpz_class w;if(!(r>>p>>w)||p>=D[j]||w==0||int(p)<=prev)throw runtime_error("factor");t.A[j].emplace_back(p,move(w));prev=p;}
   }if(r>>v)throw runtime_error("long row");
 }
 if(gzline(f,l))throw runtime_error("extra row");gzclose(f);
 for(T&t:W){mpz_divexact(t.w.get_mpz_t(),den.get_mpz_t(),t.wd.get_mpz_t());t.w*=t.wn;}
 const unsigned step=max(1u,min(64u,1800000u/(D[0]*D[1])));uint64_t eq=0,upd=0,bad=0;
 vector<mpz_class>X(size_t(step)*D[0]*D[1]);mpz_class t0,t1;
 for(unsigned s=0;s<D[2];s+=step){
   unsigned e=min(s+step,D[2]),L=e-s;for(auto& x:X)mpz_set_ui(x.get_mpz_t(),0);
   for(const auto&t:W){
      auto it0=lower_bound(t.A[2].begin(),t.A[2].end(),s,[](const auto&u,unsigned k){return u.first<k;});
      for(auto it=it0;it!=t.A[2].end()&&it->first<e;it++){
          const auto&[p,w]=*it;mpz_mul(t0.get_mpz_t(),(t.w).get_mpz_t(),w.get_mpz_t());
          size_t p0=size_t(p-s)*D[0]*D[1];
          for(const auto&[i,x]:t.A[0]){
             mpz_mul(t1.get_mpz_t(),t0.get_mpz_t(),x.get_mpz_t());size_t r=p0+size_t(i)*D[1];
             for(const auto&[j,y]:t.A[1]){mpz_addmul(X[r+j].get_mpz_t(),t1.get_mpz_t(),y.get_mpz_t());upd++;}
          }
      }
   }
   for(unsigned p=s;p<e;p++){
     size_t p0=size_t(p-s)*D[0]*D[1];unsigned z=p/a,x=p%a;
     for(unsigned i=0;i<D[0];i++)for(unsigned j=0;j<D[1];j++){const auto&u=X[p0+size_t(i)*D[1]+j];bool one=(i/b==x&&j%c==z&&i%b==j/c);
       if(one ? u!=den : u!=0){if(bad<5)cerr<<path<<" mismatch "<<i<<" "<<j<<" "<<p<<"\n";bad++;}eq++;
     }
   }
 }
 cout<<"{\"file\":\""<<path<<"\",\"shape\":["<<a<<","<<b<<","<<c<<"],\"rank\":"<<n<<",\"denominator_bits\":"<<mpz_sizeinbase(den.get_mpz_t(),2)<<",\"Brent\":"<<eq<<",\"coefficient_updates\":"<<upd<<",\"violations\":"<<bad<<"}\n"<<flush;if(bad)throw runtime_error("wrong tensor");
}
int main(int argc,char**argv){for(int i=1;i<argc;i++)try{run(argv[i]);}catch(const exception&e){cerr<<e.what()<<"\n";return 1;}return 0;}
