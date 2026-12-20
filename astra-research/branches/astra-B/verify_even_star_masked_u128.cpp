// Independent exact full-slice Brent replay directly from an FMMQ1 gzip stream.
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <algorithm>
#include <charconv>
#include <string>
#include <vector>
#include <chrono>
#include <zlib.h>
using U=unsigned __int128;using I=__int128;
using A=std::vector<std::pair<unsigned,U>>;
struct Term { U w; A b,c; };
std::string num(U x){std::string s;do{s.push_back('0'+x%10);x/=10;}while(x);std::reverse(s.begin(),s.end());return s;}
bool next(const char *&p,long long&q){while(*p==' ')p++;auto b=p;while(*p&&*p!=' '&&*p!='\n')p++;auto z=std::from_chars(b,p,q);return b!=p&&z.ec==std::errc{}&&z.ptr==p;}
int main(int argc,char** argv){
 if(argc<3)return 2;U D=std::stoull(argv[2]);if(!D)return 2;auto tim=std::chrono::steady_clock::now();gzFile f=gzopen(argv[1],"rb");if(!f)return 2;
 std::vector<char> buf(1<<24);if(!gzgets(f,buf.data(),buf.size()))return 2;unsigned m,n,p,R;
 if(std::sscanf(buf.data(),"FMMQ1 %u %u %u %u",&m,&n,&p,&R)!=4||m<1||n<1||p<1||m>1024||n>1024||p>1024||!R)return 2;
 const unsigned A0=m*n,B0=n*p,C0=p*m;if((uint64_t)B0*C0>33554432)return 2;
 std::vector<A> cuts(A0); // (term, coefficient), with A part preweighted
 std::vector<std::vector<unsigned char>> holes{{std::vector<unsigned char>(A0),std::vector<unsigned char>(B0),std::vector<unsigned char>(C0)}};
 unsigned hole_count[3]={};
 for(int j=3;j<argc;j++){unsigned a,q;char tail;if(std::sscanf(argv[j],"%u:%u%c",&a,&q,&tail)!=2||a>=3||q>=holes[a].size()||holes[a][q])return 2;holes[a][q]=1;hole_count[a]++;}
 std::vector<Term> rows(R);U bound=D;uint64_t updates=0;
 for(unsigned r=0;r<R;r++){
   if(!gzgets(f,buf.data(),buf.size()))return 2;const char* q=buf.data();long long u,v,L;
   if(!next(q,u)||!next(q,v)||!u||v<1||D%v)return 2;
   U w=U((I)u)*U(D/v);auto& t=rows[r];t.w=w;U w0=(u<0?-I(u):I(u))*(D/v);unsigned live[3];
   for(int a=0;a<3;a++){
     unsigned n0=a==0?A0:a==1?B0:C0;auto& v0=a==1?t.b:t.c;
     U s=0;long long prev=-1,j,z;if(!next(q,L)||L<1||(U)L>n0)return 2;live[a]=L;
     for(int k=0;k<L;k++){
       if(!next(q,j)||!next(q,z)||j<=prev||j>=n0||holes[a][j]||!z)return 2;prev=j;
       U x=U((I)z);if(a==0)cuts[j].push_back({r,w*x});else v0.push_back({j,x});
       s=std::max(s,U(z<0?-I(z):I(z)));
     }
     if(w0>~U(0)/s)return 2;w0*=s;
   }
   while(*q==' ')q++;if(*q!='\n'&&*q!='\0')return 2;
   if(w0>~U(0)-bound)return 2;bound+=w0;
   updates+=(uint64_t)live[0]*live[1]*live[2];
 }
 if(gzgets(f,buf.data(),buf.size()))return 2;if(gzclose(f)!=Z_OK)return 2;
 // Every signed cleared residual is smaller in absolute value than 2^128 by computed bound.
 std::vector<U> diff((uint64_t)B0*C0);uint64_t miss=0;
 for(unsigned x=0;x<A0;x++){
   unsigned i=x/n,j=x%n;std::fill(diff.begin(),diff.end(),0);
   if(!holes[0][x])for(unsigned k=0;k<p;k++)if(!holes[1][j*p+k]&&!holes[2][k*m+i])diff[(uint64_t)(j*p+k)*C0+k*m+i]=0-D;
   for(auto [t,w]:cuts[x])for(auto [y,v]:rows[t].b){auto* Q=diff.data()+(uint64_t)y*C0;U uv=w*v;for(auto [z,c]:rows[t].c)Q[z]+=uv*c;}
   for(U q:diff)miss+=q!=0;
 }
 std::cout<<"{\"shape\":["<<m<<","<<n<<","<<p<<"],\"active\":"<<R<<",\"clearing_D\":"<<num(D)<<",\"bound\":"<<num(bound)<<",\"Brent\":"<<(uint64_t)A0*B0*C0<<",\"violations\":"<<miss<<",\"updates\":"<<updates<<",\"backend\":\"direct compressed masked FMMQ1 exact u128 (strict bound)\",\"seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-tim).count()<<"}\n";
 return miss!=0;
}
