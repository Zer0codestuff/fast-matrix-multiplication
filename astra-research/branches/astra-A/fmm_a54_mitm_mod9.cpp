#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using U=std::uint64_t;
struct key{std::array<U,3> k{};bool operator==(const key&b)const{return k==b.k;}};
struct H{size_t operator()(const key&b)const {U h=0x9e3779b97f4a7c15ULL;for(auto u:b.k){h^=u;h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;}return h^(h>>31);}};
key pack(const std::vector<int>&x,int sign){key k;for(int i=0;i<(int)x.size();++i){int u=sign>0?x[i]:(9-x[i])%9;k.k[i/16]|=U(u)<<(4*(i%16));}return k;}
void update(std::vector<int>&x,const std::vector<int>&y,int sign){for(int i=0;i<(int)x.size();++i){int t=x[i]+sign*y[i];x[i]=t<0?t+9:(t>=9?t-9:t);}}
int main(int argc,char**argv){
 try{
   if(argc!=3)throw std::runtime_error("input output");
   std::ifstream f(argv[1]);int n,d;f>>n>>d;
   if(!f||n<1||n>40||d<1||d>48)throw std::runtime_error("size");
   std::vector<std::vector<int>> C(n,std::vector<int>(d));
   for(auto&v:C)for(auto&x:v){f>>x;if(!f||x<0||x>=9)throw std::runtime_error("coefficient");}
   int k=n/2,m=n-k;
   std::unordered_map<key,std::vector<U>,H> left;left.reserve(U(1)<<k);
   std::vector<int>x(d);
   U old=0;
   for(U q=0;q<(U(1)<<k);++q){
      U z=q^(q>>1);if(q){U bit=old^z;int i=__builtin_ctzll(bit);update(x,C[i],(z&bit)?1:-1);}old=z;
      left[pack(x,1)].push_back(z);
   }
   std::vector<U> masks;x.assign(d,0);old=0;
   for(U q=0;q<(U(1)<<m);++q){
      U z=q^(q>>1);if(q){U bit=old^z;int i=__builtin_ctzll(bit);update(x,C[k+i],(z&bit)?1:-1);}old=z;
      if(auto it=left.find(pack(x,-1));it!=left.end())
        for(U q0:it->second)if(U w=q0|(z<<k))masks.push_back(w);
   }
   std::sort(masks.begin(),masks.end());
   std::ofstream out(argv[2]);out<<R"({"zero_masks":[)";
   for(size_t j=0;j<masks.size();++j)out<<(j?",":"")<<masks[j];
   out<<"]}\n";std::cout<<"Enumerated "<<masks.size()<<" nonempty principal zero sums\n";
 }catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}
}
