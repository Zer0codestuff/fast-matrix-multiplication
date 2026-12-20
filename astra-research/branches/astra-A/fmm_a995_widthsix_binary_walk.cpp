#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using A=array<uint32_t,3>;using S=vector<A>;constexpr int M=21;
uint64_t id(A a){return uint64_t(a[0])|(uint64_t(a[1])<<M)|(uint64_t(a[2])<<(2*M));}
void reduce(S& s){
 s.erase(remove_if(s.begin(),s.end(),[](A a){return !(a[0]&&a[1]&&a[2]);}),s.end());
 while(true){
  bool done=false;
  for(size_t i=0;i<s.size()&&!done;i++)for(size_t j=0;j<i&&!done;j++){
   int dif=-1,n=0;
   for(int k=0;k<3;k++)if(s[i][k]!=s[j][k]){dif=k;n++;}
   if(n<=1){
    if(n){s[j][dif]^=s[i][dif];s.erase(s.begin()+i);}
    else {s.erase(s.begin()+i);s.erase(s.begin()+j);}
    done=true;
   }
  }
  if(!done)break;
 }
 sort(s.begin(),s.end());
}
uint64_t hash_s(const S&s){
 uint64_t h=0x9E3779B97F4A7C15ULL;
 for(A a:s){
  uint64_t x=id(a)+0x9E3779B97F4A7C15ULL;
  x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL;
  x=(x^(x>>27))*0x94D049BB133111EBULL;
  h^=(x^(x>>31))+ (h<<6)+(h>>2);
 }
 return h;
}
void flip(S&s,int i,int j,int k,int z){
 int l=(k+1+z)%3,r=(k+2-z)%3;
 s[i][l]^=s[j][l];s[j][r]^=s[i][r];
}
vector<array<int,3>> choices(const S&s){
 vector<array<int,3>> f;
 for(int i=0;i<(int)s.size();i++)for(int j=0;j<i;j++)
  for(int k=0;k<3;k++)if(s[i][k]==s[j][k])f.push_back({i,j,k});
 return f;
}
uint64_t full_hash_check[1]; // identities checked separately from state hashes.
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int seconds=atoi(argv[1]);int maxextra=atoi(argv[2]);unsigned seed=strtoul(argv[3],nullptr,10);
 const auto start=chrono::steady_clock::now();
 ifstream in("tmp/FMM-A995-widthsix-binary-export.txt");
 int J;in>>J;vector<S> base(J);vector<unordered_set<uint32_t>> col(J);
 for(int j=0;j<J;j++){int n,d;in>>n>>d;
  for(int i=0;i<n;i++){A a;in>>a[0]>>a[1]>>a[2];base[j].push_back(a);}
  for(int i=0;i<d;i++){uint32_t x;in>>x;col[j].insert(x);}
  reduce(base[j]);
  if(base[j].size()<size_t(n)){
   cout<<"CANDIDATE "<<j<<" "<<base[j].size()<<" 0\n";
   for(A t:base[j])cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
   return 0;
  }
 }
 vector<vector<S>> archive(J);int minlen=100,maxmixed=0;uint64_t runs=0,steps=0,seen=0,wins=0;
 vector<array<int,7>> hist(J);
 mt19937 G(seed);
 for(;;runs++){
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>=seconds)break;
  int p=G()%J,n=base[p].size();auto &H=archive[p];auto &V=col[p];
  S s=(!H.empty()&&G()%5)?H[G()%H.size()]:base[p];
  unordered_set<uint64_t> seenhere;
  int mxlocal=0;
  for(int step=0;step<150;step++,steps++){
   auto F=choices(s);
   bool grow=(F.empty()||(s.size()<n+maxextra&&G()%7==0));
   if(grow && s.size()>=n+maxextra)break;
   S cand=s;
   if(grow){
    int i=G()%s.size(),j=G()%s.size(),k=G()%3;
    if(G()%3==0)k=1;
    if(i==j||s[i][k]==s[j][k])continue;
    A a=s[i];cand[i][k]^=s[j][k];a[k]=s[j][k];
    cand.push_back(a);flip(cand,cand.size()-1,j,k,G()%2);
   }else{
    auto m=F[G()%F.size()];flip(cand,m[0],m[1],m[2],G()%2);
   }
   reduce(cand);
   int r=cand.size();
   if(r>n+maxextra)continue;
   if(!seenhere.insert(hash_s(cand)).second)continue;
   seen++;
   int m=0;for(A a:cand)m+=V.count(a[1])?0:1;
   if(r<n){
    cout<<"CANDIDATE "<<p<<" "<<r<<" "<<m<<"\n";
    for(A a:cand)cout<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";
    cout.flush();return 0;
   }
   if(r==n&&m){hist[p][m>5?5:m]++;maxmixed=max(maxmixed,m);wins++;}
   minlen=min(minlen,r);
   if(m>mxlocal||r==n){
    mxlocal=max(mxlocal,m);
    // Retain a small diversity reservoir biased toward near-minimal bridges.
    if(r<=n+2 && (r==n||m>=3)){
     if(H.size()<192)H.push_back(cand);
     else if(G()%3==0)H[G()%H.size()]=cand;
    }
   }
   if(r<=s.size() || grow || G()%20==0)s=move(cand);
  }
  if(runs%10000==0)cerr<<"progress "<<runs<<" "<<steps<<" "<<seen<<" "<<wins<<" "<<maxmixed<<"\n";
 }
 cout<<"NO_CANDIDATE "<<runs<<" "<<steps<<" "<<seen<<" "<<wins<<" "<<maxmixed<<" "<<minlen<<"\n";
 ofstream bank(argv[4]);bank<<J<<"\n";
 for(int j=0;j<J;j++){
  cout<<j<<" "<<archive[j].size();for(auto n:hist[j])cout<<" "<<n;cout<<"\n";
  bank<<archive[j].size()<<"\n";
  for(const S&s:archive[j]){bank<<s.size()<<"\n";for(A t:s)bank<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";}
 }
}
