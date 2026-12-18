#include <array>
#include <vector>
#include <unordered_set>
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
using U=uint64_t;
struct Span{
 std::array<int,8>b{};int r=0;
 bool add(int x){
  while(x){int j=31-__builtin_clz(x);if(b[j])x^=b[j];else{b[j]=x;++r;return true;}}
  return false;
 }
};
struct Rec{U r;int q,rank;};
struct M0{
 int l,q,d;
 std::array<uint8_t,256>A{};
 long long rank0=0,rank1=0,rank2=0,n1=0,n2=0;
 std::unordered_set<U>seen;
};
std::vector<std::array<int,6>> makeU(){
 std::vector<std::array<int,6>> B;
 for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if((a^b)>b){
  Span l;std::array<int,6>q{};
  for(int x=1;x<256;x++)if(!__builtin_parity(a&x)&&!__builtin_parity(b&x)&&l.add(x)){q[l.r-1]=x;if(l.r==6)break;}
  if(l.r!=6)std::abort();
  B.push_back(q);
 }
 return B;
}
bool id(const std::array<uint8_t,256>& M){for(int i=0;i<8;i++){int b=M[1<<i];if(M[b]!=b)return false;}return true;}
bool id_error(M0&M,U x,int expect){
 std::array<uint8_t,256>R{};
 Span B;
 for(int j=0;j<8;j++)B.add(int(x>>(8*j))&255);
 if(B.r!=expect)return false;
 auto val=[x](int f){int a=0;while(f){int j=__builtin_ctz(f);f&=f-1;a^=int(x>>(8*j))&255;}return a;};
 for(int j=0;j<8;j++){
  int z=M.A[1<<j]^(int(x>>(8*j))&255);
  if((M.A[z]^val(z))!=z)return false;
 }
 return true;
}
void count(M0&M,const std::vector<std::array<int,6>>& UU){
 M.rank0=id(M.A);
 for(int a=1;a<256;a++)for(int b=1;b<256;b++){
  bool ok=true;
  for(int j=0;j<8;j++){
   int z=M.A[1<<j]^((b>>j&1)?a:0);
   if((M.A[z]^(__builtin_parity(z&b)?a:0))!=z){ok=false;break;}
  }
  M.rank1+=ok;
 }
 long long sum=0;
 for(auto& U0:UU){
  Span X,Y;
  for(int x:U0){X.add(M.A[x]);Y.add(M.A[x]^x);}
  auto J=X;for(int y:Y.b)if(y)J.add(y);
  if(J.r!=X.r+Y.r)continue;
  int r=8-J.r;if(r<0||r>2)std::abort();
  if(!r)++sum;
  else if(r==1)sum+=(1<<Y.r)+(1<<X.r);
  else sum+=(1<<(2*Y.r))+(1<<(2*X.r))+6*(1<<(X.r+Y.r));
 }
 M.rank2=sum-127*M.rank1-(long long)UU.size()*M.rank0;
 if(M.rank2<0)std::abort();
 if(M.d>2&&(M.rank1||M.rank2))std::abort();
 if(M.d>1&&M.rank1)std::abort();
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 auto UU=makeU();if(UU.size()!=10795)return 2;
 std::array<M0,256> M;M.fill(M0{});
 int target=std::stoi(argv[2]),n=0;
 int l,q,d;U A;
 while(std::cin>>l>>q>>d>>A){
  if(l!=target)continue;
  auto& r=M[q];r.l=l;r.q=q;r.d=d;
  for(int x=1;x<256;x++){
   int j=__builtin_ctz(x),b=x^(1<<j),z=0;
   for(int i=0;i<8;i++)z|=int((A>>(8*i+j))&1)<<i;
   r.A[x]=r.A[b]^z;
  }
  count(r,UU);++n;
 }
 if(n!=127)return 3;
 std::ifstream in(argv[1],std::ios::binary);
 if(!in)return 4;
 Rec a;long long t1=0,t2=0;
 while(in.read(reinterpret_cast<char*>(&a),sizeof(a))){
  auto& Q=M.at(a.q);
  if(Q.l!=target||!(a.rank==1||a.rank==2)||!id_error(Q,a.r,a.rank)||!Q.seen.insert(a.r).second)
   {std::cerr<<"bad q "<<a.q<<" rank "<<a.rank<<"\n";return 5;}
  if(a.rank==1)t1++,Q.n1++;else t2++,Q.n2++;
 }
 for(auto& Q:M)if(Q.l==target){
  if(Q.rank1!=Q.n1||Q.rank2!=Q.n2){std::cerr<<Q.q<<" rank1 "<<Q.rank1<<" "<<Q.n1<<" rank2 "<<Q.rank2<<" "<<Q.n2<<"\n";return 6;}
 }
 std::cout<<"light "<<target<<" checked "<<n<<" exact counts by dual-2space extension "<<t1<<" rank1, "<<t2<<" rank2, all records distinct and verified\n";
}
