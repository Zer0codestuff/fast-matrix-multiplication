#include <array>
#include <cassert>
#include <vector>
#include <iostream>
#include <fstream>
#include <unordered_map>
#include <cstdint>
using namespace std;
using K=uint64_t;
K C[49][12];
vector<unsigned char> flag7;
unordered_map<K,int> atom8;
vector<K> cache8;
int P[11];
K cnt=0,miss=0;
K maskn(int n){K m=0;for(int j=0;j<n;j++)m|=K(1)<<P[j];return m;}
int rank_id(K S){int t=0,j=1;for(;S;S&=S-1)t+=C[__builtin_ctzll(S)][j++];return t;}
int direct8(K S){
 auto g=atom8.find(S);
 int f=7;if(g!=atom8.end())f^=g->second;
 for(K b=S;b;b&=b-1){f&=flag7[rank_id(S^(b&-b))];if(!f)break;}
 return f;
}
bool ok(int n,K S){
 if(n==8){int i=rank_id(S);return (cache8[i>>6]>>(i&63))&1;}
 int g=0;
 if(n==9){for(K b=S;b;b&=b-1){g|=direct8(S^(b&-b));if(g==7)return true;}}
 if(n==10){for(int i=0;i<10;i++)for(int j=i+1;j<10;j++){g|=direct8(S^(K(1)<<P[i])^(K(1)<<P[j]));if(g==7)return true;}}
 if(n==11){for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)for(int k=j+1;k<11;k++){g|=direct8(S^(K(1)<<P[i])^(K(1)<<P[j])^(K(1)<<P[k]));if(g==7)return true;}}
 return false;
}
void rec(int n,int p){
 if(n>=8){K m=maskn(n);if(ok(n,m)){cnt+=C[48-p][11-n];return;}
 if(n==11){++cnt;++miss;if(miss<=1000000)cout<<m<<char(10);return;}}
 for(int i=p;i<=48-(11-n);i++){P[n]=i;rec(n+1,i+1);}
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 for(int i=0;i<49;i++)for(int j=0;j<12;j++)C[i][j]=(j==0?1:(i==0?0:C[i-1][j]+C[i-1][j-1]));
 flag7.resize(C[48][7]);
 ifstream a(argv[1],ios::binary);
 a.read(reinterpret_cast<char*>(flag7.data()),flag7.size());assert(a&&a.peek()==EOF);
 ifstream b(argv[2]);int s;K m;
 while(b>>s>>m)atom8[m]|=1<<s;
 assert(atom8.size()>17044);
 cache8.resize((C[48][8]+63)/64);
 K full=(K(1)<<48)-1;int ct=0;
 for(K m=255;m<=full;){
   if(direct8(m)==7)cache8[ct>>6]|=K(1)<<(ct&63);
   K a=m&-m,b=m+a;m=b+(((m^b)/a)>>2);
   ++ct;
 }
 assert(ct==C[48][8]);cerr<<"cert8 cached"<<endl;
 rec(0,0);
 assert(cnt==C[48][11]);cerr<<"count "<<cnt<<" misses "<<miss<<endl;
}
