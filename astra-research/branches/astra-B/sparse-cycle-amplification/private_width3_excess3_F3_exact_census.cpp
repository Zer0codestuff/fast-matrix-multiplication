// Exhaust fixed private excess d=3 in characteristic 3, 5, or 7.
// Gate projections of rank1 3x3 matrices modulo scalar I, then projective feature codes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <chrono>
using namespace std;

using M8=array<int,8>;
const int maxExtra=10;
struct Sub { int dim=0, rank=0; array<int,maxExtra> slots{}; array<array<int,maxExtra>,maxExtra> basis{}; array<array<int,3>,maxExtra> tuple{}; };
int main(int argc,char**argv){
    const int p=3;
    int powp[9]={1};for(int i=1;i<=8;++i)powp[i]=powp[i-1]*p;
    const int N=powp[8];
    auto mod=[&](int a){return (a%p+p)%p;};
    auto en=[&](M8 a){int h=0;for(int u=0;u<8;++u)h+=powp[u]*mod(a[u]);return h;};
    vector<M8> dec(N);
    for(int u=0;u<N;++u)for(int i=0;i<8;++i)dec[u][i]=u/powp[i]%p;
    vector<int8_t> lift(N,-1);
    // Build exact lift table (rank-one projection injective when width >= 3).
    for(int a=0;a<27;++a)for(int b=0;b<27;++b){
        int R[9];for(int i=0;i<3;++i)for(int j=0;j<3;++j)R[3*i+j]=mod((a/powp[i]%p)*(b/powp[j]%p));
        M8 x{};
        for(int i=1;i<9;++i)x[i-1]=mod(R[i]-(i%4==0?R[0]:0));
        auto n=en(x); if(lift[n]!=-1&&lift[n]!=R[0])return 8; lift[n]=R[0];
    }
    vector<int> D; for(int z=0;z<N;++z)if(lift[z]>=0)D.push_back(z);
    if(D.size()!=339)return 9;
    vector<uint16_t> add(N*N), neg(N);
    for(int a=0;a<N;++a){
        M8 nv{};for(int i=0;i<8;++i)nv[i]=mod(-dec[a][i]);neg[a]=en(nv);
        for(int b=0;b<N;++b){
            int z=0;for(int i=0;i<8;++i){int u=dec[a][i]+dec[b][i];if(u>=p)u-=p;z+=u*powp[i];}
            add[a*N+b]=z;
        }
    }
    auto sum=[&](int a,int b){return int(add[a*N+b]);};
    auto sc=[&](int a,int x){return a==0?0:(a==1?x:int(neg[x]));};
    vector<array<int,3>> X;
    for(int a=0;a<3;++a)for(int b=0;b<3;++b)if(a||b)X.push_back({1,a,b});
    for(int b=1;b<3;++b)X.push_back({0,1,b});
    array<Sub,1<<maxExtra> S{};
    for(int m=0;m<1024;++m){
        for(int j=0;j<10;++j)if((m>>j)&1)S[m].slots[S[m].dim++]=j;
    }
    uint64_t vn=0, helpful=0, updates=0, full=0, allowhist[11]={};
    array<int,10> lower;
    for(int B:D)for(int C:D){
        for(int j=0;j<10;++j)lower[j]=sum(sc(X[j][1],B),sc(X[j][2],C));
        for(int A:D){
            ++vn;
            int allowed=0, useful=0;
            array<int,10> alpha{};
            for(int j=0;j<10;++j){
                int z=X[j][0]?sum(A,lower[j]):lower[j];
                if(lift[z]<0)continue;
                allowed|=1<<j;
                alpha[j]=mod(lift[z]-X[j][0]*lift[A]-X[j][1]*lift[B]-X[j][2]*lift[C]);
                if(alpha[j])useful|=1<<j;
            }
            int al=__builtin_popcount(allowed);
            allowhist[al]++;
            if(al<4||!useful)continue;
            ++helpful;
            for(int mask=allowed;mask;mask=(mask-1)&allowed){
                if(!(mask&useful))continue;
                Sub &s=S[mask];
                if(s.dim<4||s.dim>6||s.rank==s.dim)continue;
                array<int,10> v{};
                for(int l=0;l<s.dim;++l)v[l]=alpha[s.slots[l]];
                for(int l=0;l<s.dim;++l){
                    if(!v[l]) continue;
                    if(s.basis[l][l]){
                        int c=v[l];
                        for(int h=l;h<s.dim;++h)v[h]=mod(v[h]-c*s.basis[l][h]);
                    }else{
                        int c=v[l]; // inverse over F3
                        for(int h=l;h<s.dim;++h)s.basis[l][h]=mod(c*v[h]);
                        s.tuple[l]={A,B,C};
                        ++s.rank;++updates;
                        if(s.rank==s.dim)++full;
                        break;
                    }
                }
            }
        }
    }
    cout<<"{\n  \"p\":3,\"dyad_lift_table\":"<<D.size()<<",\"triples\":"<<vn<<",\"useful_maps\":"<<helpful
        <<",\"row_updates\":"<<updates<<",\"full_masks\":"<<full<<",\n  \"allow_hist\":[";
    for(int i=0;i<11;++i)cout<<(i?",":"")<<allowhist[i];
    cout<<"],\n  \"by_size\":{";
    for(int sz=4;sz<=6;++sz){
        int hr[11]={};
        for(int mask=0;mask<1024;++mask)if(S[mask].dim==sz)hr[S[mask].rank]++;
        cout<<(sz==4?"":",")<<"\""<<sz<<"\":[";
        for(int r=0;r<=sz;++r)cout<<(r?",":"")<<hr[r];
        cout<<"]";
    }
    cout<<"},\n  \"extra_points\":[";
    for(int j=0;j<10;++j)cout<<(j?",":"")<<"["<<X[j][0]<<","<<X[j][1]<<","<<X[j][2]<<"]";
    cout<<"],\n  \"examples\":[";
    bool first=true;
    for(int sz=4;sz<=6;++sz){
        for(int mask=0;mask<1024;++mask){
            auto &s=S[mask];
            if(s.dim!=sz||s.rank<sz)continue;
            if(!first)cout<<",";first=false;
            cout<<"{\"k\":"<<sz<<",\"mask\":"<<mask<<",\"triples\":[";
            for(int j=0;j<sz;++j)cout<<(j?",":"")<<"["<<s.tuple[j][0]<<","<<s.tuple[j][1]<<","<<s.tuple[j][2]<<"]";
            cout<<"]}";
            break;
        }
    }
    cout<<"]\n}\n";
}

