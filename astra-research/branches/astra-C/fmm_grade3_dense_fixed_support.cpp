/* Exact support relaxation: seven one-hot-in-grade C3 seeds, one arbitrary
   fixed rank-one term. We ignore (0,0,0) completely and solve the other grades. */
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <set>
#include <string>
using namespace std;
template<class T> void log_num(const char *n,T x){fprintf(stderr,"%s %lld\n",n,(long long)x);}
constexpr int Sz=216;
using Bits=bitset<Sz>;
struct Seed{uint32_t g;Bits b;int code,w;};
vector<Seed> H,L;
array<vector<int>,Sz> Bin;
array<vector<int>,24> Gin;
vector<int> hh,ll;
int GID[243],BID[243];
constexpr uint32_t ALL=(1u<<24)-1;
long long visits=0, leaf[8]={};
long long support_good_but_fixed_unchecked=0;
long long cap=500000000ll;
bool limit=false;
FILE* out=nullptr;
pair<Bits,Bits> put(const Bits& once,const Bits& many,const Bits& add){
    return {(once^add)&~many,many|(once&add)};
}
int pc(uint32_t x){return __builtin_popcount(x);}
int idx(int p,int q,int i,int j,int k){return ((((p*3+q)*3+i)*3+j)*3+k);}
void witness(uint32_t G,const Bits& U,const Bits& V){
    fprintf(out,"witness good=%u bad_single=%zu repeated_bad=%zu high=",G,U.count(),V.count());
    for(int i:hh)fprintf(out,"%d,",H[i].code);
    fprintf(out," low=");for(int i:ll)fprintf(out,"%d,",L[i].code);
    fprintf(out,"\n");fflush(out);
}
bool dfslo(int d,uint32_t G,const Bits& U,const Bits& V){
    if(++visits>cap){limit=true;return true;}
    const int need=pc(ALL^G);
    if(need>3*d || (int)U.count()>8*d-need)return false;
    if(!need && U.none()){++support_good_but_fixed_unchecked;witness(G,U,V);return true;}
    if(d==0)return false;
    const int gain=max(0,need-3*(d-1));
    const vector<int>* p=nullptr;
    auto better=[&](const vector<int>& a){if(!p||a.size()<p->size())p=&a;};
    for(int i=0;i<24;i++)if(!(G>>i&1))better(Gin[i]);
    for(int i=0;i<Sz;i++)if(U[i])better(Bin[i]);
    for(int e:*p){
        const Seed& s=L[e];
        if(s.w<gain || pc(s.g&~G)<gain)continue;
        if((int)U.count()-(int)(U&s.b).count()>8*(d-1)-pc(ALL^(G|s.g)))continue;
        auto [u,v]=put(U,V,s.b);
        ll.push_back(e);
        if(dfslo(d-1,G|s.g,u,v))return true;
        ll.pop_back();
    }
    return false;
}
bool dfshi(int k,int d,int j,uint32_t G,const Bits& U,const Bits& V){
    if(pc(G)+4*d+3*(7-k)<24)return false;
    if(!d){++leaf[k];return dfslo(7-k,G,U,V);}
    for(int i=j;i+(k==7?1:d)<=int(H.size());i++){
        auto [u,v]=put(U,V,H[i].b);
        hh.push_back(i);if(dfshi(k,d-1,i+(k==7?0:1),G|H[i].g,u,v))return true;
        hh.pop_back();
    }
    return false;
}
int main(int argc,char**argv){
    if(argc>1)cap=stoll(argv[1]);
    out=fopen("C-FMM-46-orbit22-onehot-densefixed-result.txt","w");
    fill(GID,GID+243,-1);fill(BID,BID+243,-1);
    int g=0,b=0;
    for(int p=0;p<3;p++)for(int q=0;q<3;q++)if(p||q)
      for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++){
        if(j==(i+p)%3&&k==(i+p+q)%3)GID[idx(p,q,i,j,k)]=g++;
        else BID[idx(p,q,i,j,k)]=b++;
      }
    set<pair<uint32_t,string>> done;
    for(int e=0;e<(1<<18);e++){
        int d[9],n=e;for(int z=0;z<9;z++){d[z]=(n&3)-1;n>>=2;}
        uint32_t g=0;Bits b;
        for(int p=0;p<3;p++)for(int q=0;q<3;q++)if(p||q){
            int i=d[p],j=d[3+q],k=d[6+(6-p-q)%3];
            if(min({i,j,k})<0)continue;
            int id=idx(p,q,i,j,k);
            if(GID[id]>=0)g|=1u<<GID[id];
            else b[BID[id]]=1;
        }
        if(!g&&b.none())continue;
        if(!done.emplace(g,b.to_string()).second)continue;
        (pc(g)==4?H:L).push_back({g,b,e,pc(g)});
    }
    log_num("high",H.size());log_num("low",L.size());
    for(int s=0;s<(int)L.size();s++){
        for(int i=0;i<24;i++)if(L[s].g>>i&1)Gin[i].push_back(s);
        for(int i=0;i<Sz;i++)if(L[s].b[i])Bin[i].push_back(s);
    }
    for(int k=7;k>=3;k--){
        bool r=dfshi(k,k,0,0,Bits(),Bits());
        fprintf(out,"k=%d leaves=%lld visits=%lld found=%lld limit=%d\n",k,leaf[k],visits,support_good_but_fixed_unchecked,limit);
        fflush(out);
        fprintf(stderr,"k=%d leaves=%lld visits=%lld found=%lld limit=%d\n",k,leaf[k],visits,support_good_but_fixed_unchecked,limit);
        if(r)break;
    }
    fclose(out);
}
