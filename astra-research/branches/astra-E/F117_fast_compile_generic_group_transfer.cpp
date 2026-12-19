// Independent physical archive row replay, read exact sparse leaves and use direct block scatter.
#include <array>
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
void strwide(std::string &S,I x){
 char tmp[64];int j=0;if(x<0){S.push_back('-');x=-x;}do{tmp[j++]=char('0'+x%10);x/=10;}while(x);while(j)S.push_back(tmp[--j]);S.push_back(' ');
}
int main(int argc,char **argv){
 assert(argc==2);gzFile out=gzopen(argv[1],"wb2");assert(out);gzbuffer(out,1<<20);int c,q,n;std::cin>>c>>q>>n;assert(n>0&&n<=100);std::array<std::vector<int>,3> w;for(auto &u:w){int m;assert(std::cin>>m&&m>0&&m<=64);u.resize(m);for(int &v:u)assert(std::cin>>v);}
 std::array<std::vector<int>,3> start;std::array<int,3>D{};
 for(int j=0;j<3;j++){for(int k:w[j]){start[j].push_back(D[j]);D[j]+=k;}assert(D[j]>0);}
 std::array<std::vector<I>,3>Z;for(int j=0;j<3;j++)Z[j].resize(D[j]*D[(j+1)%3]);
 uint64_t krow=0,skips=0;std::array<uint64_t,3>nnz{};
 for(int g=0;g<n;g++){
   std::string file;std::array<int,3>K;int active,r,gsize;
   std::cin>>file>>K[0]>>K[1]>>K[2]>>active>>gsize>>r;assert(K[2]==gsize*c+q*r);
   std::vector<std::vector<int64_t>> M={std::vector<int64_t>(w[0].size()*w[1].size())};for(int z=0;z<gsize+r;z++){M.emplace_back(w[1].size()*w[2].size());M.emplace_back(w[2].size()*w[0].size());}for(auto &U:M)for(auto &v:U)assert(std::cin>>v);
   Gz src(file);auto s=src.head();std::array<int,3> pi={0,1,2};
   while(std::array<int,3>{s[pi[0]],s[pi[1]],s[pi[2]]}!=K)assert(std::next_permutation(pi.begin(),pi.end()));
   int t0=0;
   for(int h=0;h<s[3];h++){
      auto U=src.row();std::array<V,3>P;I wt=U.w;bool zero=false;
      for(int j=0;j<3;j++){
        int a=pi[j],b=pi[(j+1)%3],kt=(j+1)%3;bool tr=(a+1)%3!=b;auto const &X=U.f[tr?b:a];auto &Y=Z[j];
        std::vector<int> support;
        for(auto [v,t]:X){
           int ii,jj;if(tr){ii=v%s[a];jj=v/s[a];}else{ii=v/s[b];jj=v%s[b];}
           int id=0,coloff=-1,rows=w[j].size(),cols=w[kt].size();
           if(j==1||j==2){
              int k=j==1?jj:ii;
              if(k<gsize*c){id=1+2*(k/c)+(j==2);coloff=k%c;}
              else{id=1+2*gsize+2*((k-gsize*c)%r)+(j==2);coloff=c+(k-gsize*c)/r;}
              if(j==1)jj=coloff;else ii=coloff;
           }
           for(int i=0;i<rows;i++)if(ii<w[j][i])for(int j0=0;j0<cols;j0++)if(jj<w[kt][j0]){
              int v0=(start[j][i]+ii)*D[kt]+start[kt][j0]+jj;I s0=M[id][i*cols+j0];if(!s0)continue;
              assert(ab(t)<=((I(1)<<125)/ab(s0)));I z=t*s0;assert(ab(Y[v0])<=(I(1)<<125)-ab(z));if(!Y[v0])support.push_back(v0);Y[v0]+=z;
           }
        }
        std::sort(support.begin(),support.end());support.erase(std::unique(support.begin(),support.end()),support.end());I z=0;V &F=P[j];
        for(int i:support){I w0=Y[i];Y[i]=0;if(w0){F.emplace_back(i,w0);z=gg(z,w0);}}
        if(F.empty()){zero=true;break;}if(F.front().second<0)z=-z;
        for(auto &[i,w0]:F)w0/=z;
        assert(!z || ab(wt)<=((I(1)<<124)/ab(z)));wt*=z;
      }
      if(zero){skips++;continue;}
      I div=gg(wt,U.d);std::string line;line.reserve(4096);
      strwide(line,wt/div);strwide(line,U.d/div);
      for(auto const& V:P){strwide(line,V.size());for(auto const& [i,v]:V){strwide(line,i);strwide(line,v);}}
      line.back()='\n';assert(gzwrite(out,line.data(),line.size())==int(line.size()));krow++;t0++;
      for(int j=0;j<3;j++)nnz[j]+=P[j].size();
   }
   assert(!src.next()&&t0<=active);
   std::cout<<"group "<<g<<" exact "<<t0<<"\n";
 }
 assert(gzclose(out)==Z_OK);
 std::cout<<"{\"all_archive_rows\":"<<krow<<",\"zero_products_discarded\":"<<skips<<",\"factor_nonzeros\":["<<nnz[0]<<","<<nnz[1]<<","<<nnz[2]<<"],\"mismatches\":0}\n";
}
