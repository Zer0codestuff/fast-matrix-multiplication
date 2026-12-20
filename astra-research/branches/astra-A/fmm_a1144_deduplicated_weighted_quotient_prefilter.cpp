#include <array>
#include <unordered_set>
#include <vector>
#include <cstdlib>
#include <cstdio>
#include <iostream>
#include <chrono>
#include <cstdint>
using namespace std;
constexpr int MAXD=16,MAXN=55;
int n,d,k,target,p1=103,p2=107;
array<int,MAXN>weight;
struct Row{array<int,MAXD>v{};};
array<Row,MAXN>R1,R2;
array<int,256>I1,I2;
using Basis=array<Row,MAXD>;
inline int mod(int x,int p){int r=x%p;return r<0?r+p:r;}
unordered_set<uint64_t> masks;
uint64_t nodes=0,leaves=0,deficient=0,rich=0,rejected=0,capacity=0,maxmass=0;
long long seconds=75;bool output_def=false,cut=false;
chrono::steady_clock::time_point deadline;
void inv(int p,array<int,256>&I){
    for(int u=1;u<p;u++)for(int j=1;j<p;j++)if(u*j%p==1){I[u]=j;break;}
}
bool append(Basis&B,Row x,int p,const array<int,256>&I){
    for(int i=0;i<d;i++)if(x.v[i]){
        if(!B[i].v[i]){
            int c=I[x.v[i]];for(int j=i;j<d;j++)x.v[j]=x.v[j]*c%p;
            B[i]=x;return true;
        }
        int a=x.v[i];
        for(int j=i;j<d;j++)x.v[j]=mod(x.v[j]-a*B[i].v[j],p);
    }
    return false;
}
bool contains(const Basis&B,Row x,int p){
    for(int i=0;i<d;i++)if(x.v[i]){
        int a=x.v[i];if(!B[i].v[i])return false;
        for(int j=i;j<d;j++)x.v[j]=mod(x.v[j]-a*B[i].v[j],p);
    }
    return true;
}
void sweep(int s,int rem,int r1,int r2,const Basis&A,const Basis&B,uint64_t S){
    ++nodes;if((nodes&4095)==0&&chrono::steady_clock::now()>=deadline){cut=true;return;}
    if(!rem){
        ++leaves; int p;const Basis *C; const array<Row,MAXN>*W;
        if(r1==k){p=p1;C=&A;W=&R1;}
        else if(r2==k){p=p2;C=&B;W=&R2;}
        else{++deficient;if(output_def)printf("D %llx\n",(unsigned long long)S);return;}
        int mass=0;uint64_t Q=0;
        for(int i=0;i<n;i++)if((S>>i&1)||contains(*C,(*W)[i],p)){Q|=uint64_t(1)<<i;mass+=weight[i];}
        if(uint64_t(mass)>maxmass)maxmass=mass;
        if(mass<target){++rejected;return;}
        ++rich;if(!masks.insert(Q).second)return;printf("R %llx %llx %d\n",(unsigned long long)S,(unsigned long long)Q,mass);
        return;
    }
    for(int i=s;i+rem<=n&&!cut;i++){
        Basis C=A,D=B;bool b1=append(C,R1[i],p1,I1),b2=append(D,R2[i],p2,I2);
        sweep(i+1,rem-1,r1+b1,r2+b2,C,D,S|(uint64_t(1)<<i));
    }
}
int main(int argc,char**argv){
    if(argc>1)seconds=atoll(argv[1]);if(argc>2)output_def=atoi(argv[2]);
    if(!(cin>>n>>d>>k>>target)||n>MAXN||d>MAXD||k>d||d<=0)return 2;
    inv(p1,I1);inv(p2,I2);
    for(int i=0;i<n;i++){
      cin>>weight[i];for(int j=0;j<d;j++){long long x;cin>>x;R1[i].v[j]=mod(x%p1,p1);R2[i].v[j]=mod(x%p2,p2);}
    }
    deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
    Basis A{},B{};sweep(0,k,0,0,A,B,0);
    printf("TOTAL %s %llu %llu deficient %llu rich %llu rejected %llu maxmass %llu\n",cut?"partial":"complete",
      (unsigned long long)nodes,(unsigned long long)leaves,(unsigned long long)deficient,
      (unsigned long long)rich,(unsigned long long)rejected,(unsigned long long)maxmass);
}
