#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_map>
using namespace std;
using u=uint64_t;
struct tri { u R[8]{};int m[8]{},r=0,dep=0;
 void add(u x,int f){for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1){x^=R[j];f^=m[j];}
   if(x){R[r]=x;m[r]=f;r++;}else dep|=f;}
 u rem(u x)const{for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1)x^=R[j];return x;}
};
using triple=array<u,3>;
using mul=array<tri,3>;
vector<triple>T;vector<int>Names;unordered_map<u,u>M[3];
int n;u cnt[9]{},pass=0,maxd[7]{};
array<int,8> current{};
void step(int d,int low,const mul& F){
 cnt[d]++;
 if(d==8){
    for(int i=0;i<8;i++)if((!(F[0].dep>>i&1))+(!(F[1].dep>>i&1))+(!(F[2].dep>>i&1))>=2)return;
    ++pass;maxd[max({F[0].r,F[1].r,F[2].r})]++;
    for(int j:current)cout<<Names[j]<<' ';cout<<'\n';return;
 }
 if(n-low<8-d)return;
 u c=((1ull<<n)-1)^((1ull<<low)-1);
 for(int h=0;h<3;h++)if(F[h].r==6){
    u v=0,w=0;
    for(int j=1;j<64;j++){
       w^=F[h].R[__builtin_ctz(j)];
       auto it=M[h].find(w);
       if(it!=M[h].end())v|=it->second;
    }
    c&=v;
    if(__builtin_popcountll(c)<8-d)return;
 }
 for(u s=c;s;s^=s&-s){
    int i=__builtin_ctzll(s);
    if(n-i<8-d)break;
    current[d]=i;
    mul Q=F;
    for(int h=0;h<3;h++)Q[h].add(T[i][h],1<<d);
    step(d+1,i+1,Q);
 }
}
int main(){
 cin>>n;if(n>63)return 1;
 T.resize(n);Names.resize(n);
 for(int i=0;i<n;i++){
   cin>>Names[i];for(int h=0;h<3;h++){cin>>T[i][h];M[h][T[i][h]]|=1ull<<i;}
 }
 mul F{};step(0,0,F);
 cerr<<"scope "<<n<<" no peel "<<pass<<endl;
 for(int h=0;h<9;h++)cerr<<h<<' '<<cnt[h]<<endl;
 for(int h=0;h<7;h++)if(maxd[h])cerr<<"max marginal "<<h<<" cases "<<maxd[h]<<endl;
}
