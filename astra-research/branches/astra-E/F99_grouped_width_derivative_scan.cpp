// Literal fixed outer-coordinate splits; exact integer counters, interval sign handled separately.
#include <array>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;using U=uint32_t;
struct Term{U a,b;int w;};struct Pair{U a,b,c,d;int w;};
vector<Term>A;vector<Pair>B,C;int n;double t;uint64_t cases=0,negative=0;double best=0,endbest=1e100;U minim=0,endmask=0;int Csingle=0,Cpair=0;int I0,I1;array<int,7> global;
void check(U H){int m=__builtin_popcount(H);assert(m>=1&&m<n);++cases;int a0=0,a1=0,b0=0,b1=0,c0=0,c1=0,c2=0,G0=0,G1=0;
 for(auto [a,b,w]:A){a0+=w;a1+=w*bool((a&H)&&(b&H));}
 for(auto [a,b,c,d,w]:B){b0+=w;int G=bool((a&H)&&(b&H))+bool((c&H)&&(d&H));b1+=w*bool(G);G0+=w*(G==1);G1+=w*(G==2);}
 for(auto [a,b,c,d,w]:C){c0+=w;int q1=bool((a&H)&&(b&H)),q2=bool((c&H)&&(d&H));c1+=w*q1;c2+=w*q2;G0+=w*(q1+q2==1);G1+=w*(q1+q2==2);}
 int i0=2*(n*a1-m*a0);int i1=2*(n*b1-m*b0)+n*(c1+c2)-2*m*c0;double d=i0+exp2(t)*i1;
 if(d<best){best=d;I0=i0;I1=i1;minim=H;global={a0,a1,b0,b1,c0,c1,c2};}if(d<0)++negative;double e=(a1+G0+exp2(t)*G1)/pow(double(n)*n*m,t);if(e<endbest){endbest=e;endmask=H;Csingle=a1+G0;Cpair=G1;}
}
void rec(U m,int k,int t){if(t>0&&t<=k)check(m);if(!k)return;for(int i=t?32-__builtin_clz(m):0;i<n;++i)rec(m|(U(1)<<i),k-1,t+1);}
void fixed(U m,int k,int start,bool inv){if(!k){U all=n==32?~U(0):(U(1)<<n)-1;check(inv?all^m:m);return;}for(int i=start;i+k<=n;i++)fixed(m|(U(1)<<i),k-1,i+1,inv);}
int main(int argc,char**argv){ios::sync_with_stdio(false);cin.tie(nullptr);int a,b,c;cin>>n>>a>>b>>c>>t;t/=3;A.resize(a);B.resize(b);C.resize(c);for(auto &[a,b,w]:A)cin>>a>>b>>w;for(auto &Z:{&B,&C})for(auto &[a,b,c,d,w]:*Z)cin>>a>>b>>c>>d>>w;
 int top=argc>1?stoi(argv[1]):3;for(int z=1;z<=top;z++){fixed(0,z,0,false);fixed(0,z,0,true);}mt19937 Gen(517777);U all=n==32?~U(0):(U(1)<<n)-1;for(int k=0;k<20000;k++){U m=Gen()&all;if(m && m!=all)check(m);}
 cout<<"{\"cases\":"<<cases<<",\"negative\":"<<negative<<",\"best\":"<<best<<",\"best_mask\":"<<minim<<",\"derivative_coefficients\":["<<I0<<","<<I1<<"],\"counts\":[";
 for(int j=0;j<7;j++)cout<<(j?",":"")<<global[j];cout<<"],\"best_crop_pressure\":"<<endbest<<",\"best_crop_mask\":"<<endmask<<",\"best_crop_single\":"<<Csingle<<",\"best_crop_pair\":"<<Cpair<<"}\n";
}
