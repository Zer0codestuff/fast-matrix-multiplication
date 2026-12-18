#include <cstdio>
#include <vector>
#include <array>
#include <utility>
#include <algorithm>
#include <fstream>
#include <cstdint>
#include <numeric>
#include <cstdlib>
#include <gmpxx.h>
using P=std::pair<int,int>;
long P1=65521,P2=65519,L=P1*P2;
long pos(long a,long m){a%=m;if(a<0)a+=m;return a;}
bool reconstruct(long m,long n,long& a,long& b){
  if(!m&&!n){a=0;b=1;return true;}
  long z=m+P1*pos((n-m)*32760,P2); // 2^-1=32760 mod65519
  long x=L,y=z,u=0,v=1;
  static long B=46329;
  while(y>B){
    long q=x/y,tmp=x-q*y;x=y;y=tmp;
    tmp=u-q*v;u=v;v=tmp;
  }
  if(v<0)y=-y,v=-v;
  if(!v||v>B||std::gcd(y,v)!=1||std::gcd(v,L)!=1||pos(y-z*v,L))return false;
  a=y;b=v;return true;
}
int main(int argc,char**argv){
  if(argc!=6)return 1;
  std::ifstream in(argv[1]);int n;std::array<int,3>d;in>>n>>d[0]>>d[1]>>d[2];
  std::vector<std::array<std::vector<P>,3>> S(n);
  for(auto& T:S)for(auto& r:T){int c;in>>c;r.resize(c);for(auto& v:r)in>>v.first>>v.second;}
  int U=d[0]*d[1]*d[2];
  std::ifstream fa(argv[2],std::ios::binary),fb(argv[3],std::ios::binary);
  int na,ma,nb,mb;
  fa.read((char*)&na,4);fa.read((char*)&ma,4);fb.read((char*)&nb,4);fb.read((char*)&mb,4);
  if(na!=nb||ma!=mb)return 2;
  std::vector<std::array<int,3>> layout(ma),lb(ma);
  fa.read((char*)layout.data(),12*ma);fb.read((char*)lb.data(),12*ma);
  if(layout!=lb)return 3;
  std::vector<std::vector<P>> cols(ma);
  long edges=0;
  for(int j=0;j<ma;j++){
    auto [i,k,a]=layout[j];
    int l=(k+1)%3,m=(k+2)%3;
    std::array<int,3> z;z[k]=a;
    for(auto X:S[i][l])for(auto Y:S[i][m]){
      z[l]=X.first;z[m]=Y.first;
      cols[j].emplace_back((z[0]*d[1]+z[1])*d[2]+z[2],X.second*Y.second*(k==2?9:1));
    }
    edges+=cols[j].size();
  }
  printf("exact derivative support %ld, vectors %d\n",edges,na);fflush(stdout);
  std::vector<uint8_t> dirty(n,0);std::ifstream tags(argv[4]);int j;while(tags>>j)dirty.at(j)=1;
  std::ofstream out(argv[5]);out<<"idx status slots dirty_slots nnz common_den positive_bad\n";
  std::ofstream small(std::string(argv[5])+".small");
  std::vector<uint16_t> aa(ma),bb(ma);
  int good=0,badrr=0,badid=0;
  std::vector<int> active;std::vector<std::pair<long,long>> c(ma);
  std::vector<__int128> res(U);
  for(int v=0;v<na;v++){
    fa.read((char*)aa.data(),2*ma);fb.read((char*)bb.data(),2*ma);active.clear();
    std::vector<uint8_t> support(n,0);mpz_class den(1);
    bool ok=true;int ns=0,ds=0;
    for(int j=0;j<ma;j++){
      if(!aa[j]&&!bb[j])continue;
      long a,b;
      if(!reconstruct(aa[j],bb[j],a,b)){ok=false;break;}
      c[j]={a,b};active.push_back(j);support[layout[j][0]]=1;
      mpz_lcm_ui(den.get_mpz_t(),den.get_mpz_t(),b);
    }
    for(int j=0;j<n;j++)if(support[j])ns++,ds+=dirty[j];
    if(!ok){badrr++;out<<v<<" RR 0 0 0 0 0\n";continue;}
    long bad=0;
    // At most 5.9e6 updates, max coordinate 65521 CRT reconstruction bound,
    // input integer coefficient products bounded by 144000. If den fits
    // unsigned long even this global L1 bound is < 2^127.
    if(den.fits_ulong_p()){
      unsigned long D=den.get_ui();
      std::fill(res.begin(),res.end(),0);
      for(int j:active){
        auto [a,b]=c[j];__int128 z=__int128(a)*(D/b);
        for(auto [r,w]:cols[j])res[r]+=z*w;
      }
      for(auto a:res)if(a)bad++;
    }else{
      std::vector<mpz_class> R(U);
      for(int j:active){
        auto [a,b]=c[j];mpz_class w0=(den/b)*a;
        for(auto [r,w]:cols[j])R[r]+=w0*w;
      }
      for(auto& w:R)if(w!=0)bad++;
    }
    if(bad){badid++;out<<v<<" ID "<<ns<<" "<<ds<<" "<<active.size()<<" "<<den<<" "<<bad<<"\n";continue;}
    good++;out<<v<<" OK "<<ns<<" "<<ds<<" "<<active.size()<<" "<<den<<" 0\n";
    if(ns<=20&&ds){
      small<<"v "<<v<<" "<<ns<<" "<<ds<<" "<<active.size()<<"\n";
      for(int j:active){auto i=layout[j];auto [a,b]=c[j];small<<i[0]<<" "<<i[1]<<" "<<i[2]<<" "<<a<<" "<<b<<"\n";}
    }
    if(v%50==0){printf("row %d good %d badrr %d badid %d\n",v,good,badrr,badid);fflush(stdout);}
  }
  printf("checked %d rational reconstructions: exact %d, nonreconstruct %d, false identity %d\n",na,good,badrr,badid);
}
