// Independent physical archive row replay, read exact sparse leaves and use direct block scatter.
#include <array>
#include <random>
#include <algorithm>
#include <assert.h>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#include <zlib.h>
using I=__int128_t;using V=std::vector<std::pair<int,I>>;
I ab(I a){return a>0?a:-a;}
I gg(I a,I b){a=ab(a);b=ab(b);while(b){I c=a%b;a=b;b=c;}return a;}
struct Record{I w,d;std::array<V,3> f;};
struct Gz {
   gzFile f=nullptr; char buf[1<<16];int pos=0,n=0;
   Gz(std::string const &p):f(gzopen(p.c_str(),"rb")){assert(f);}
   ~Gz(){gzclose(f);}
   char next(){if(pos==n){n=gzread(f,buf,sizeof(buf));pos=0;if(n<=0)return 0;}return buf[pos++];}
   I read(){char c;do c=next();while(c&&c<=32);assert(c);I s=1,x=0;if(c=='-'){s=-1;c=next();}assert('0'<=c&&c<='9');do{assert(x<(I(1)<<118));x=x*10+(c-'0');c=next();}while('0'<=c&&c<='9');assert(c<=32);return s*x;}
   std::array<int,4> head(){assert(next()=='F'&&next()=='M'&&next()=='M'&&next()=='Q'&&next()=='1');return {int(read()),int(read()),int(read()),int(read())};}
   Record row(){Record r; r.w=read();r.d=read();assert(r.w&&r.d>0);for(auto &u:r.f){int k=int(read());u.resize(k);int prev=-1;for(auto &[i,z]:u){i=int(read());z=read();assert(i>prev&&z);prev=i;}}return r;}
};
using u64=uint64_t;using Z=std::array<u64,4>;
const int pr=65521;
int md(I t){t%=pr;return t<0?t+pr:t;}
int inverse(int x){assert(x);int n=pr-2;u64 z=1;for(;n;n>>=1,x=(u64(x)*x)%pr)if(n&1)z=z*x%pr;return int(z);}
Z mul(const Z&A,const Z&B){return {(A[0]*B[0]+A[1]*B[2])%pr,(A[0]*B[1]+A[1]*B[3])%pr,(A[2]*B[0]+A[3]*B[2])%pr,(A[2]*B[1]+A[3]*B[3])%pr};}
int main(int argc,char **argv){assert(argc==2);Gz in(argv[1]);auto [a,b,c,n]=in.head();std::array<std::vector<Z>,3>A,B,Y,C;std::array<unsigned,3> seeds={13698,567890,119872};
 for(int s=0;s<3;s++){std::mt19937 mt(seeds[s]);A[s].resize(a*b);B[s].resize(b*c);Y[s].resize(a*c);C[s].resize(a*c);for(auto *u:{&A[s],&B[s]})for(auto &z:*u)for(auto &w:z)w=mt()%pr;assert(mul(A[s][0],B[s][0])!=mul(B[s][0],A[s][0]));}
 u64 nz=0;for(int u=0;u<n;u++){
    Record R=in.row();int w=md(R.w);w=(u64(w)*inverse(md(R.d)))%pr;
    std::array<Z,3>x{},y{};
    for(int h=0;h<2;h++){
       auto &Z0=h?y:x;auto &Z1=h?B:A;
       for(auto [i,z]:R.f[h]){u64 k=md(z);for(int s=0;s<3;s++)for(int l=0;l<4;l++)Z0[s][l]+=k*Z1[s][i][l];}
       for(auto &z:Z0)for(u64 &q:z)q%=pr;
    }
    std::array<Z,3>p;for(int k=0;k<3;k++)p[k]=mul(x[k],y[k]);
    for(auto [g,z0]:R.f[2]){int i=g%a,j=g/a;u64 g0=(u64(w)*md(z0))%pr;for(int k=0;k<3;k++)for(int h=0;h<4;h++)Y[k][i*c+j][h]+=g0*p[k][h];}
    for(auto &v:R.f)nz+=v.size();
 }
 assert(!in.next());
 for(int s=0;s<3;s++)for(int i=0;i<a;i++)for(int j=0;j<c;j++){Z w{};for(int k=0;k<b;k++){auto z=mul(A[s][i*b+k],B[s][k*c+j]);for(int d=0;d<4;d++)w[d]+=z[d];}for(int d=0;d<4;d++)assert(w[d]%pr==Y[s][i*c+j][d]%pr);}
 std::cout<<"{\"shape\":["<<a<<","<<b<<","<<c<<"],\"archive_rows\":"<<n<<",\"factor_nonzeros\":"<<nz<<",\"prime\":"<<pr<<",\"noncommuting_block_probe_outputs\":"<<u64(a)*c*3*4<<",\"mismatches\":0,\"scope\":\"physical archive probe; stronger exact compositional proof is separate\"}\n";
}
