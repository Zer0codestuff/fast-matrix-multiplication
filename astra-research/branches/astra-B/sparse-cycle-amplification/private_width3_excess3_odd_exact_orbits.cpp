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
    vector<V> X;
    for(int a=0;a<p;++a)for(int b=0;b<p;++b)if(a||b)X.push_back({1,a,b});
    for(int b=1;b<p;++b)X.push_back({0,1,b});
    assert(X.size()<64);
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
    int inv[7]={};for(int t=1;t<p;++t){for(int u=1;u<p;++u)if(mod(u*t)==1)inv[t]=u;assert(inv[t]);}
    uint64_t total=0,useful_maps=0,updates=0;
    vector<uint64_t> good(X.size()+1), all(good.size()), useful(good.size());
    array<unordered_map<uint64_t,S>,7> states;
    for(int at=0;at<int(Atypes.size());++at){
        const int a=Atypes[at];
        const int typ=min(at,2);
        for(int b:Btypes[typ])for(int c=0;c<num;++c){
            ++total;
            uint64_t allowed=0, nz=0;
            array<int,64> al{};
            int da=D[a][0], db=D[b][0], dc=D[c][0];
            for(int j=0;j<int(X.size());++j){
                const V &x=X[j];
                uint32_t s=add(add(DX[a][x[0]],DX[b][x[1]]),DX[c][x[2]]);
                int q=idx(s);
                if(lift[q]<0)continue;
                allowed|=1ull<<j;
                al[j]=mod(lift[q]-x[0]*da-x[1]*db-x[2]*dc);
                if(al[j]) nz|=1ull<<j;
            }
            const int sz=__builtin_popcountll(allowed);
            all[sz]++;
            if(sz<4||!nz)continue;
            good[sz]++;
            useful[__builtin_popcountll(nz)]++;
            ++useful_maps;
            if(count_only)continue;
            array<int,6> ix{};
            auto dfs=[&](auto &self,uint64_t choices,uint64_t mask,int level)->void{
                if(level>=4&&(mask&nz)){
                    auto &s=states[level][mask];
                    if(s.rank<level){
                        R row{};for(int i=0;i<level;++i)row[i]=al[ix[i]];
                        for(int i=0;i<level;++i){
                            if(row[i]==0)continue;
                            if(s.echelon[i][i]){
                                const int t=row[i];
                                for(int j=i;j<level;++j)row[j]=mod(row[j]-t*s.echelon[i][j]);
                            }else{
                                const int t=inv[row[i]];
                                for(int j=i;j<level;++j)s.echelon[i][j]=mod(t*row[j]);
                                s.pick[i]={word(D[a]),word(D[b]),word(D[c])};
                                s.rank++;updates++;
                                break;
                            }
                        }
                    }
                }
                if(level==6)return;
                while(choices){
                    const uint64_t bit=choices&-choices;
                    ix[level]=__builtin_ctzll(bit);
                    choices^=bit;
                    if(level+1>=4||__builtin_popcountll(choices)>=3-level)
                        if((mask|choices|bit)&nz)self(self,choices,mask|bit,level+1);
                }
            };
            dfs(dfs,allowed,0,0);
        }
    }
    cout<<"{\n\"prime\":"<<p<<",\"projective_points\":"<<X.size()+3<<",\"dyads\":"<<num
      <<",\"triads\":"<<total<<",\"centralizers\":["<<centralizer[0].size()<<","<<centralizer[1].size()
      <<"],\"second_arm_orbits\":["<<Btypes[0].size()<<","<<Btypes[1].size()<<","<<Btypes[2].size()
      <<"],\"useful_maps\":"<<useful_maps<<",\"row_updates\":"<<updates<<",\n";
    auto countarray=[&](const char* n,vector<uint64_t> v){
        cout<<'"'<<n<<"\":[";for(int j=0;j<int(v.size());++j)cout<<(j?",":"")<<v[j];cout<<"],\n";
    };
    countarray("allow_hist",all);countarray("useful_allow_hist",good);countarray("useful_nonzero_hist",useful);
    cout<<"\"points\":[";
    for(int j=0;j<int(X.size());++j){V x=X[j];cout<<(j?",":"")<<"["<<x[0]<<","<<x[1]<<","<<x[2]<<"]";}
    cout<<"],\n\"by_size\":{";
    for(int k=4;k<=6;++k){
        uint64_t allk=1;
        for(int i=0;i<k;++i)allk=allk*(X.size()-i)/(i+1);
        vector<uint64_t> hist(k+1);hist[0]=allk-states[k].size();
        for(auto &q:states[k])hist[q.second.rank]++;
        cout<<(k==4?"":",")<<'"'<<k<<"\":[";
        for(int j=0;j<=k;++j)cout<<(j?",":"")<<hist[j];
        cout<<"]";
    }
    cout<<"},\n\"examples\":[";
    bool first=true;
    for(int k=4;k<=6;++k){
        uint64_t m=~0ull;
        for(auto &q:states[k])if(q.second.rank==k)m=min(m,q.first);
        if(m==~0ull)continue;
        cout<<(first?"":",")<<"{\"k\":"<<k<<",\"mask\":"<<m<<",\"encoded_dyads\":[";
        for(int j=0;j<k;++j){
            auto t=states[k][m].pick[j];cout<<(j?",":"")<<"["<<t[0]<<","<<t[1]<<","<<t[2]<<"]";
        }
        cout<<"]}";first=false;
    }
    cout<<"]\n}\n";
}
