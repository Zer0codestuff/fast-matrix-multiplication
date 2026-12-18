// E06. Exact coefficient-orbit verification for FMMQ1. It first verifies
// weighted group equivariance; orbit metadata alone are never trusted.
#define main legacy_fmm_verify_main
#include "../../../verify.cpp"
#undef main
#include <chrono>
#include <fstream>
#include <unordered_map>

struct Label {
    int group=-1, id=0, type=0;
};
struct Meta {
    int ng=0;
    std::array<std::vector<Label>,3> labels;
    std::array<int,16> order{};
    explicit Meta(const char* file,const Scheme& s) {
        std::ifstream in(file);
        std::string magic;int m,n,p;
        require(bool(in>>magic>>m>>n>>p>>ng) && magic=="FMMORB1" && m==s.m && n==s.n && p==s.p
                && ng>=0 && ng<=16,"invalid metadata header");
        const int shape[]={m,n,p};
        for (int a=0;a<3;++a)for(int i=0;i<shape[a];++i) {
            Label x;
            require(bool(in>>x.group>>x.id>>x.type) && x.group>=-1 && x.group<ng && x.id>=0 && x.id<64
                    && x.type>=0 && x.type<=1,"invalid coordinate label");
            labels[a].push_back(x);
            if(x.group>=0) order[x.group]=std::max(order[x.group],x.id+1);
        }
        std::string trailing;
        require(!(in>>trailing),"trailing metadata");
        for(int g=0;g<ng;++g) require(order[g]>=2,"empty or singleton active group");
        for(int a=0;a<3;++a) for(int g=0;g<ng;++g) for(int t=0;t<2;++t) {
            std::vector<int> seen(order[g]);
            for(const auto& l:labels[a])if(l.group==g && l.type==t)++seen[l.id];
            for(int j:seen)require(j==1,"active labels are not a complete coordinate family");
        }
    }
};
using Maps=std::array<std::vector<int>,3>;
Maps maps_for(const Meta& a,int g,int j) {
    std::array<std::vector<int>,3> p;
    for(int h=0;h<3;++h)for(int i=0;i<int(a.labels[h].size());++i) {
        const auto& l=a.labels[h][i];int k=i;
        if(l.group==g&&(l.id==j||l.id==j+1)) {
            int v=l.id==j?j+1:j;k=-1;
            for(int t=0;t<int(a.labels[h].size());++t) {
                const auto& z=a.labels[h][t];
                if(z.group==g && z.id==v && z.type==l.type){k=t;break;}
            }
            require(k>=0,"generator not defined on every coordinate");
        }
        p[h].push_back(k);
    }
    Maps q;
    for(int h=0;h<3;++h) {
        const auto &v=p[h], &w=p[(h+1)%3];
        for(auto x:v)for(auto y:w)q[h].push_back(x*int(w.size())+y);
    }
    return q;
}
void raw_append(std::string& k, const auto& v) {
    k.append(reinterpret_cast<const char*>(&v),sizeof(v));
}
std::string key(const Term& t,const Maps* maps) {
    std::array<Form,3> rows=t.f;
    Wide w=t.scale;
    for(int f=0;f<3;++f) {
        auto& r=rows[f];
        if(maps) {for(auto& x:r)x.first=(*maps)[f][x.first];std::sort(r.begin(),r.end());}
        I g=0;
        for(auto [i,v]:r)g=std::gcd(g,std::abs(v));
        if(r.front().second<0)g=-g;
        for(auto& [i,v]:r)v/=g;
        w*=g;
    }
    std::string out;
    raw_append(out,w);
    for(auto& r:rows) {
        int n=int(r.size());raw_append(out,n);
        for(auto [i,v]:r){raw_append(out,i);raw_append(out,v);}
    }
    return out;
}
int certify_equivariance(const Scheme& s,const Meta& a) {
    using Dict=std::unordered_map<std::string,int>;
    Dict base; base.reserve(s.terms.size()*2);
    for(const auto& t:s.terms)++base[key(t,nullptr)];
    int tests=0;
    for(int g=0;g<a.ng;++g)for(int j=0;j<a.order[g]-1;++j) {
        auto maps=maps_for(a,g,j);Dict count;count.reserve(base.size()*2);++tests;
        for(const auto& t:s.terms) {
            auto k=key(t,&maps);auto it=base.find(k);
            if(it==base.end()||++count[k]>it->second)
                throw std::runtime_error("weighted symmetry confirmation failed");
        }
    }
    return tests;
}
using State=std::array<std::uint8_t,16>;
bool add(State& s,const Label& l) {
    if(l.group<0)return true;
    auto& z=s[l.group];
    if(l.id>z)return false;
    if(l.id==z)++z;
    return true;
}
bool aligned(const Meta& info,int role,int v,State& s) {
    const auto& A=info.labels[role];const auto& B=info.labels[(role+1)%3];
    const int stride=int(B.size());
    return add(s,A[v/stride]) && add(s,B[v%stride]);
}
struct Stats {std::int64_t checks=0,updates=0;int xrep=0;};
template<class Acc> Stats representative_equations(const Scheme& s,const Meta& a) {
    std::vector<Form> by(s.a);
    for(int j=0;j<s.rank;++j)for(auto [x,v]:s.terms[j].f[0])by[x].push_back({j,v});
    std::vector<Acc> slice(s.b*s.c);
    std::vector<std::uint8_t> eligible(s.b*s.c), goodY(s.b);
    std::vector<int> chosen;chosen.reserve(s.b*s.c);
    Stats stat;
    for(int x=0;x<s.a;++x) {
        State sx{};if(!aligned(a,0,x,sx))continue;
        ++stat.xrep;chosen.clear();
        std::fill(goodY.begin(),goodY.end(),0);
        for(int y=0;y<s.b;++y) {
            State sy=sx;if(!aligned(a,1,y,sy))continue;
            goodY[y]=1;
            for(int z=0;z<s.c;++z) {
                State w=sy;if(!aligned(a,2,z,w))continue;
                int p=y*s.c+z;chosen.push_back(p);slice[p]=0;eligible[p]=1;
            }
        }
        const int i=x/s.n,j=x%s.n;
        for(int k=0;k<s.p;++k) {
            const int p=(j*s.p+k)*s.c+k*s.m+i;
            if(eligible[p])slice[p]=-Acc(s.denom);
        }
        for(auto [ri,u]:by[x]) {
            const auto& t=s.terms[ri];const Acc su=Acc(t.scale)*u;
            for(auto [y,v]:t.f[1])if(goodY[y]) {
                const Acc suv=su*v;
                for(auto [z,w]:t.f[2])if(eligible[y*s.c+z]) {
                    slice[y*s.c+z]+=suv*w;++stat.updates;
                }
            }
        }
        stat.checks+=std::int64_t(chosen.size());
        for(int p:chosen) {
            require(slice[p]==0,"coefficient mismatch on representative orbit");
            eligible[p]=0;
        }
    }
    return stat;
}

#ifndef FMM_ORBIT_LIBRARY
int main(int argc,char** argv) {
    if(argc!=3){std::cerr<<"usage: verify_orbit SCHEME.txt.gz META.txt\n";return 2;}
    try {
        using Clock=std::chrono::steady_clock;
        const auto a=Clock::now(); Scheme s(argv[1]);Meta meta(argv[2],s);const auto b=Clock::now();
        int g=certify_equivariance(s,meta);const auto c=Clock::now();
        Stats r= s.bound<=std::numeric_limits<I>::max()?representative_equations<I>(s,meta):representative_equations<Wide>(s,meta);
        const auto d=Clock::now();
        const auto ms=[](auto a,auto b){return std::chrono::duration_cast<std::chrono::microseconds>(b-a).count();};
        std::cout<<"{\"symmetry_generators_checked\":"<<g<<",\"equations\":"<<r.checks<<",\"all_equations\":"<<std::int64_t(s.a)*s.b*s.c
                 <<",\"first_mode_representatives\":"<<r.xrep<<",\"raw_updates_on_representatives\":"<<r.updates<<",\"mismatches\":0"
                 <<",\"parse_microseconds\":"<<ms(a,b)<<",\"symmetry_microseconds\":"<<ms(b,c)<<",\"equation_microseconds\":"<<ms(c,d)<<"}\n";
    } catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}

#endif
