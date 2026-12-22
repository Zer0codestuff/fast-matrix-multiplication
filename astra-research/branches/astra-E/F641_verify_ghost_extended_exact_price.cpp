#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct W{long long a,b;};
static W w[4096];static bool alive[4096],has[4096];static int L[3][4][16][16];
static bool ge0(W z){
 auto [a,b]=z;
 if(a>=0&&b>=0)return true;
 if(a<0&&b<=0)return false;
 __int128 aa=(__int128)a*a,bb=(__int128)11*b*b;
 return a>=0?aa>=bb:bb>=aa;
}
int main(){
 ifstream in("F592_TEMPLATE_INPUT.txt");
 int nt,no;if(!(in>>nt>>no)||nt!=1197)return 2;
 for(int i=0,x;i<no;i++)in>>x;
 vector<vector<array<int,3>>> T(nt);
 for(auto&t:T){int k;in>>k;t.resize(k);for(auto&r:t)for(int &x:r)in>>x;}
 ifstream ww("F641_LOOKAHEAD_GHOST_EXTENDED_PRICE_INTEGER.tsv");
 long long D;if(!(ww>>D)||D<=0)return 3;
 int s,count=0;long long a,b;
 while(ww>>s>>a>>b){
    if(s<0||s>=4096||has[s]||!ge0({a,b})||(a==0&&b==0))return 4;
    has[s]=true;w[s]={a,b};count++;
 }
 if(w[4095].a!=D||w[4095].b!=0||count!=2397)return 5;
 const int mark[3]={0,2,3};
 for(int g=0;g<3;g++)for(int c=0;c<4;c++)for(int P=0;P<16;P++)for(int A0=0;A0<16;A0++){
    int U=0;
    for(int s=0;s<4;s++)if(A0>>s&1)for(int S=0;S<4;S++){
       int z=s^(c&S);
       if((P>>z&1)&&!(z==mark[g]&&S==mark[g]))U|=1<<S;
    }
    L[g][c][P][A0]=U;
 }
 for(int id=0;id<4096;id++){
   int a=id>>8,b=id>>4&15,c=id&15;
   for(int i=0;i<2;i++)for(int k=0;k<2;k++)for(int j=0;j<2;j++)
      if((a>>(2*i+k)&1)&&(b>>(2*k+j)&1)&&(c>>(2*j+i)&1))alive[id]=true;
   if(has[id]&&!alive[id])return 6;
 }
 uint64_t all=0,eq=0,unknown=0;
 for(int id=0;id<4096;id++)if(has[id]){
   W bound{3*w[id].a+11*w[id].b,w[id].a+3*w[id].b};
   int A=id>>8,B=id>>4&15,C=id&15;
   for(int cc=0;cc<8;cc++){
      int i=cc>>2,k=cc>>1&1,j=cc&1;
      for(int ti=0;ti<nt;ti++){
         W val{0,0};
         for(auto&t:T[ti]){
            int na=L[0][2*i+k][A][t[0]],nb=L[1][2*k+j][B][t[1]],nc=L[2][2*j+i][C][t[2]],next=(na<<8)|(nb<<4)|nc;
            if(alive[next]){
               if(!has[next])unknown++;
               val.a+=w[next].a;val.b+=w[next].b;
            }
         }
         W diff{val.a-bound.a,val.b-bound.b};all++;
         if(!diff.a&&!diff.b)eq++;
         if(!ge0(diff)){cerr<<"violation state "<<id<<" action "<<cc<<" "<<ti<<" diff "<<diff.a<<" "<<diff.b<<endl;return 7;}
      }
   }
 }
 ifstream nf("F639_REAL_VISIBLE_CLUSTER_ROW_EXTENSIONS.tsv");int n_extra=0;
 for(int s,k;nf>>s>>k;){
    W cmp{0,0};
    for(int j=0;j<k;j++){int z;nf>>z;cmp.a+=w[z].a;cmp.b+=w[z].b;}
    if(!ge0({cmp.a-3*w[s].a-11*w[s].b,cmp.b-w[s].a-3*w[s].b}))return 8;
    n_extra++;
 }
 cout<<"extra exact ghost rows "<<n_extra<<endl;
 cout<<"source states "<<count<<" exact inequalities "<<all<<" equality "<<eq<<" outside-weight-live edges "<<unknown<<" all valid"<<endl;
}
