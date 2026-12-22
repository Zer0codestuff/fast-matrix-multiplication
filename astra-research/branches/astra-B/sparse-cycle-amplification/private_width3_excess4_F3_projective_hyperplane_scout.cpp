// Simultaneous-similarity orbit reduced odd-field census, d=3, w=3.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using V=array<int,3>;
using M=array<int,9>;
using W=array<uint32_t,7>;
using R=array<int,6>;
struct S {
    array<R,6> echelon{};
    array<array<uint64_t,3>,6> pick{};
    int rank=0;
};
uint32_t pattern(int a){return uint32_t(a)*0x11111111u;}
int main(int argc,char**argv){
    const int p=argc>1?atoi(argv[1]):3, count_only=argc>2?atoi(argv[2]):0;
    assert(p==3||p==5||p==7);
    int power[9]={1};for(int i=1;i<=8;++i)power[i]=p*power[i-1];
    auto mod=[&](int a){return (a%p+p)%p;};
    auto add=[&](uint32_t a,uint32_t b){
        const uint32_t s=a+b;
        return s-(((s+pattern(8-p))&pattern(8))>>3)*uint32_t(p);
    };
    auto idx=[&](uint32_t pack){
        int x=0;
        for(int i=7;i>=0;--i)x=p*x+((pack>>(4*i))&15u);
        return x;
    };
    auto compress=[&](M N){
        uint32_t code=0;
        for(int i=1;i<9;++i)code|=uint32_t(mod(N[i]-(i%4==0)*N[0]))<<(4*(i-1));
        return code;
    };
    auto word=[&](M N){
        uint64_t code=0;
        for(int i=0;i<9;++i)code|=uint64_t(N[i])<<(4*i);
        return code;
    };
    auto invert=[&](M Z)->M{
        M A=Z, B{1,0,0,0,1,0,0,0,1};
        for(int j=0;j<3;++j){
            int k=j;while(k<3&&!A[3*k+j])++k;
            if(k==3)return M{};
            for(int i=0;i<3;++i){swap(A[3*j+i],A[3*k+i]);swap(B[3*j+i],B[3*k+i]);}
            int v=1;while(mod(v*A[3*j+j])!=1)++v;
            for(int i=0;i<3;++i){A[3*j+i]=mod(v*A[3*j+i]);B[3*j+i]=mod(v*B[3*j+i]);}
            for(int k=0;k<3;++k)if(k!=j){
                int v=A[3*k+j];
                for(int i=0;i<3;++i){A[3*k+i]=mod(A[3*k+i]-v*A[3*j+i]);B[3*k+i]=mod(B[3*k+i]-v*B[3*j+i]);}
            }
        }
        return B;
    };
    auto mm=[&](M X,M Y){
        M Z{};for(int i=0;i<3;++i)for(int j=0;j<3;++j)
            Z[3*i+j]=mod(X[3*i]*Y[j]+X[3*i+1]*Y[3+j]+X[3*i+2]*Y[6+j]);
        return Z;
    };
    vector<int8_t> lift(power[8],-1);
    vector<bool> touched(power[8],false);
    vector<M> D;
    vector<W> DX;
    vector<int> rankmap(power[8],-1);
    int zero=0,nil=0,e=0;
    vector<int> trace(p);
    for(int u=0;u<power[3];++u)for(int v=0;v<power[3];++v){
        V a{u%p,u/p%p,u/(p*p)}, b{v%p,v/p%p,v/(p*p)};
        M m{};
        for(int i=0;i<3;++i)for(int j=0;j<3;++j)m[3*i+j]=mod(a[i]*b[j]);
        const int n=idx(compress(m));
        if(lift[n]>=0){assert(lift[n]==m[0]);continue;}
        lift[n]=m[0];
        W scaled{};
        for(int l=1;l<p;++l){
            M mm=m;for(int &x:mm)x=mod(x*l);
            scaled[l]=compress(mm);
        }
        rankmap[n]=D.size();
        if(m==M{})zero=D.size();
        if(m==(M{0,1,0,0,0,0,0,0,0}))nil=D.size();
        if(m[0]>0 && m==(M{m[0],0,0,0,0,0,0,0,0}))trace[m[0]]=D.size();
        D.push_back(m);DX.push_back(scaled);
    }
    const int num=D.size();
    assert(num==1+(power[3]-1)*(power[3]-1)/(p-1));
    using V4=array<int,4>;
    vector<V4> X;
    for(int q=0;q<4;++q)
        for(int i=1;i<power[3-q];++i){
            V4 v{};v[q]=1;
            for(int j=q+1;j<4;++j)v[j]=i/power[j-q-1]%p;
            X.push_back(v);
        }
    assert(X.size()==36);
    vector<vector<pair<M,M>>> centralizer(2);
    auto insert=[&](int t,M A){M B=invert(A);if(B!=M{})centralizer[t].push_back({A,B});};
    for(int a=1;a<p;++a)for(int i=1;i<p;++i)for(int b=0;b<p;++b)for(int c=0;c<p;++c)for(int h=0;h<p;++h){
        insert(0,{a,b,c,0,a,0,0,h,i});
    }
    for(int a=1;a<p;++a)for(int u=0;u<p;++u)for(int v=0;v<p;++v)for(int x=0;x<p;++x)for(int y=0;y<p;++y){
        if(mod(u*y-v*x))insert(1,{a,0,0,0,u,v,0,x,y});
    }
    vector<int> Atypes{zero,nil};
    for(int t=1;t<p;++t)Atypes.push_back(trace[t]);
    vector<vector<int>> Btypes(3);
    Btypes[0]=Atypes;
    for(int phase=0;phase<2;++phase){
        fill(touched.begin(),touched.end(),false);
        for(int b=0;b<num;++b){
            if(touched[idx(DX[b][1])])continue;
            Btypes[phase+1].push_back(b);
            for(auto &pair:centralizer[phase]){
                M z=mm(mm(pair.first,D[b]),pair.second);
                int t=idx(compress(z));
                assert(lift[t]==z[0]);
                touched[t]=true;
            }
        }
        for(int b=0;b<num;++b)assert(touched[idx(DX[b][1])]);
    }
    uint64_t all[37]={}, good[37]={}, total=0;
    unordered_map<uint64_t,vector<array<uint64_t,2>>> rows;
    auto thirds=[&](int a,int b,int c){
        array<uint32_t,36> head{};
        array<int,36> A0{};
        for(int j=0;j<36;++j){
            auto x=X[j];
            head[j]=add(add(DX[a][x[0]],DX[b][x[1]]),DX[c][x[2]]);
            A0[j]=x[0]*D[a][0]+x[1]*D[b][0]+x[2]*D[c][0];
        }
        for(int d=0;d<num;++d){
            ++total;
            uint64_t m=0, X1=0, X2=0;
            for(int j=0;j<36;++j){
                int y=X[j][3];
                int v=idx(add(head[j],DX[d][y]));
                if(lift[v]<0)continue;
                const uint64_t bit=1ull<<j;
                m|=bit;
                const int al=mod(lift[v]-A0[j]-y*D[d][0]);
                if(al==1)X1|=bit;
                if(al==2)X2|=bit;
            }
            const int sz=__builtin_popcountll(m);
            all[sz]++;
            if((X1||X2)&&sz>=11){
                good[sz]++;
                if(X1>X2)swap(X1,X2);
                rows[m].push_back({X1,X2});
            }
        }
    };
    for(int at=0;at<int(Atypes.size());++at)
        for(int b:Btypes[min(at,2)])for(int c=0;c<num;++c)
            thirds(Atypes[at],b,c);
    int masks[37]={}, rn[37]={};
    for(auto &kv:rows){
        int n=__builtin_popcountll(kv.first);
        auto &v=kv.second;
        sort(v.begin(),v.end());
        v.erase(unique(v.begin(),v.end()),v.end());
        masks[n]++; rn[n]+=v.size();
    }
    cout<<"{\n\"total\":"<<total<<",\n";
    auto emit=[&](const char *name,int n,auto list){
        cout<<'"'<<name<<"\":[";
        for(int j=0;j<n;++j)cout<<(j?",":"")<<list[j];
        cout<<"],\n";
    };
    emit("allow_hist",37,all);
    emit("useful_allow_hist",37,good);
    emit("masks_by_size",37,masks);
    emit("rows_by_size",37,rn);
    cout<<"\"allowed\":[\n";
    bool first=true;
    vector<uint64_t> ord;
    for(auto &r:rows)ord.push_back(r.first);
    sort(ord.begin(),ord.end());
    for(auto m:ord){
        cout<<(first?"":",\n")<<"["<<m<<",[";
        bool b=true;
        for(auto v:rows[m]){cout<<(b?"":",")<<"["<<v[0]<<","<<v[1]<<"]";b=false;}
        cout<<"]]";
        first=false;
    }
    cout<<"\n]\n}\n";
}
