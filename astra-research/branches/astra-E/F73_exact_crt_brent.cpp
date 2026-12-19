// Exact rational coefficient verification by a proven CRT no-wrap bound.
#include <gmpxx.h>
#include <zlib.h>
#include <vector>
#include <array>
#include <string>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <algorithm>
struct Reader{
 gzFile f=nullptr; char buf[1<<16];int n=0,pos=0;Reader(char const*s):f(gzopen(s,"rb")){assert(f);}~Reader(){gzclose(f);}
 char next(){if(pos==n){n=gzread(f,buf,sizeof(buf));pos=0;if(n<=0)return 0;}return buf[pos++];}
 mpz_class number(){std::string s;char c;do c=next();while(c&&c<=32);assert(c);if(c=='-'){s.push_back(c);c=next();}assert('0'<=c&&c<='9');do{s.push_back(c);c=next();}while('0'<=c&&c<='9');assert(c<=32);return mpz_class(s);}
};
using V=std::vector<std::pair<int,mpz_class>>;
struct Term{mpz_class num,den,w;std::array<V,3> f;};
int main(int argc,char**argv){
 assert(argc==2);Reader G(argv[1]);assert(G.next()=='F'&&G.next()=='M'&&G.next()=='M'&&G.next()=='Q'&&G.next()=='1');int m=G.number().get_ui(),n=G.number().get_ui(),p=G.number().get_ui(),rr=G.number().get_ui();int a=m*n,b=n*p,c=p*m;
 std::vector<Term>T(rr);mpz_class D=1,coeff_bound;int nz=0;
 for(auto &t:T){t.num=G.number();t.den=G.number();mpz_lcm(D.get_mpz_t(),D.get_mpz_t(),t.den.get_mpz_t());assert(t.num!=0&&t.den>0);
  for(int j=0;j<3;j++){int k=G.number().get_ui(),prev=-1;assert(k>0);while(k--){int i=G.number().get_ui();mpz_class z=G.number();assert(i>prev&&i<(j==0?a:j==1?b:c)&&z!=0);prev=i;t.f[j].emplace_back(i,z);nz++;}}
 }
 assert(!G.next());coeff_bound=D;
 for(auto &t:T){t.w=t.num*(D/t.den);mpz_class s=abs(t.w);for(auto const&v:t.f){mpz_class x=0;for(auto const&[i,z]:v)if(abs(z)>x)x=abs(z);s*=x;}coeff_bound+=s;}
 mpz_class P=1,Q=(1u<<30);std::vector<uint32_t>pr;
 while(P<=2*coeff_bound){mpz_nextprime(Q.get_mpz_t(),Q.get_mpz_t());assert(Q<(1u<<31));P*=Q;pr.push_back(Q.get_ui());}
 std::vector<uint32_t>z(b*c);
 for(uint32_t q:pr){
   uint32_t d=mpz_fdiv_ui(D.get_mpz_t(),q);
   struct M{uint32_t t;std::vector<std::pair<int,uint32_t>> f[3];};std::vector<M>U(rr);std::vector<std::vector<std::pair<int,uint32_t>>>by(a);
   for(int t=0;t<rr;t++){
     U[t].t=mpz_fdiv_ui(T[t].w.get_mpz_t(),q);for(int h=0;h<3;h++)for(auto const&[i,x]:T[t].f[h])U[t].f[h].emplace_back(i,mpz_fdiv_ui(x.get_mpz_t(),q));
     for(auto const&[i,x]:U[t].f[0])by[i].emplace_back(t,x);
   }
   for(int i=0;i<a;i++){
     std::fill(z.begin(),z.end(),0);for(int j=0;j<p;j++)z[((i%n)*p+j)*c+j*m+i/n]=d?q-d:0;
     for(auto const&[t,x]:by[i]){uint32_t X=uint64_t(U[t].t)*x%q;for(auto const&[b0,y]:U[t].f[1]){uint32_t Y=uint64_t(X)*y%q;auto*z0=z.data()+b0*c;
        for(auto const&[c0,w]:U[t].f[2])z0[c0]=(z0[c0]+uint64_t(Y)*w)%q;}}
     for(uint32_t x:z)assert(x==0);
   }
 }
 std::cout<<"{\"shape\":["<<m<<","<<n<<","<<p<<"],\"rank\":"<<rr<<",\"nonzeros\":"<<nz<<",\"equations\":"<<uint64_t(a)*b*c<<",\"denominator\":"<<D<<",\"bound\":"<<coeff_bound<<",\"prime_product\":"<<P<<",\"primes\":[";for(int j=0;j<(int)pr.size();j++)std::cout<<(j?",":"")<<pr[j];std::cout<<"],\"violations\":0}\n";
}
