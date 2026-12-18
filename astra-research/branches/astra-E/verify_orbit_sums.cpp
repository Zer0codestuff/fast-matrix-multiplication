// E07. Verify the identity directly from compressed orbit representatives.
#define FMM_ORBIT_LIBRARY
#include "verify_orbit.cpp"
#undef FMM_ORBIT_LIBRARY
#include <functional>

struct Canon {
    const Meta& meta;
    int idx[3][16][64][2]{};
    std::array<int,3> dims;
    explicit Canon(const Meta& a):meta(a) {
        for(int r=0;r<3;++r) {
            dims[r]=int(a.labels[r].size());
            for(int i=0;i<dims[r];++i) {
                auto l=a.labels[r][i];if(l.group>=0)idx[r][l.group][l.id][l.type]=i;
            }
        }
    }
    int mapped(int r,int i,const std::array<std::array<int,64>,16>& p)const {
        auto l=meta.labels[r][i];
        return l.group<0?i:idx[r][l.group][p[l.group][l.id]][l.type];
    }
    struct St {
        std::array<std::uint8_t,6> groups{}, ids{}, images{};
        int n=0;
        std::array<std::uint8_t,16> counts{};
    };
    int canon(int r,int i,St& st)const {
        auto l=meta.labels[r][i];
        if(l.group<0)return i;
        for(int k=0;k<st.n;++k)if(st.groups[k]==l.group && st.ids[k]==l.id)
            return idx[r][l.group][st.images[k]][l.type];
        auto j=st.counts[l.group]++;
        st.groups[st.n]=l.group;st.ids[st.n]=l.id;st.images[st.n]=j;++st.n;
        return idx[r][l.group][j][l.type];
    }
    int coordinate(int r,int f,St& st)const {
        int s=(r+1)%3,w=dims[s];
        int x=canon(r,f/w,st), y=canon(s,f%w,st);
        return x*w+y;
    }
    int orbit_size(const Term& w,int requested)const {
        std::array<std::vector<int>,16> used;
        auto add=[&](int role,int j){
            auto l=meta.labels[role][j];
            if(l.group>=0)used[l.group].push_back(l.id);
        };
        for(int r=0;r<3;++r)for(auto [i,x]:w.f[r]) {
            int k=(r+1)%3;add(r,i/dims[k]);add(k,i%dims[k]);
        }
        Wide allocations=1,work=1,aut_inside=1;
        std::array<std::array<int,64>,16> P;
        for(auto& q:P)std::iota(q.begin(),q.end(),0);
        const auto base=key(w,nullptr);
        auto matches=[&](){
            Term v=w;
            for(int r=0;r<3;++r) {
                int s=(r+1)%3;
                for(auto& [x,c]:v.f[r])x=mapped(r,x/dims[s],P)*dims[s]+mapped(s,x%dims[s],P);
                std::sort(v.f[r].begin(),v.f[r].end());
            }
            return key(v,nullptr)==base;
        };
        // A weighted-term automorphism sends twins to twins because it
        // conjugates preserving transpositions. Within-class permutations
        // all preserve the term; only the quotient of equally-sized classes
        // needs explicit testing.
        struct Packet {int group;std::vector<std::vector<int>> classes;};
        std::vector<Packet> blocks;
        for(int g=0;g<meta.ng;++g) {
            auto& L=used[g];std::sort(L.begin(),L.end());L.erase(std::unique(L.begin(),L.end()),L.end());
            for(int j=0;j<int(L.size());++j)allocations=times(allocations,meta.order[g]-j);
            std::vector<std::vector<int>> cc;
            for(int x:L) {
                bool done=false;
                for(auto& cls:cc) {
                    int y=cls.front();std::swap(P[g][x],P[g][y]);bool ok=matches();std::swap(P[g][x],P[g][y]);
                    if(ok){cls.push_back(x);done=true;break;}
                }
                if(!done)cc.push_back({x});
            }
            std::sort(cc.begin(),cc.end(),[](const auto& a,const auto& b){return a.size()<b.size();});
            for(int i=0;i<int(cc.size());) {
                int j=i+1;
                while(j<int(cc.size())&&cc[j].size()==cc[i].size())++j;
                for(int t=i;t<j;++t)for(int k=1;k<=int(cc[t].size());++k)aut_inside=times(aut_inside,k);
                if(j-i>1) {
                    for(int k=1;k<=j-i;++k) work=times(work,k);
                    blocks.push_back({g,{cc.begin()+i,cc.begin()+j}});
                }
                i=j;
            }
        }
        require(work<=1000000,"unsupported representative quotient-stabilizer size");
        if(blocks.empty()) {
            require(allocations%aut_inside==0 && allocations/aut_inside==requested,"incorrect orbit size for twins");
            return requested;
        }
        Wide aut_out=0;
        auto traverse=[&](auto&& self,int j)->void {
            if(j==int(blocks.size())) {
                if(matches())++aut_out;
                return;
            }
            const auto& B=blocks[j];std::vector<int> order(B.classes.size());std::iota(order.begin(),order.end(),0);
            do {
                for(int k=0;k<int(order.size());++k)for(int z=0;z<int(B.classes[k].size());++z)
                    P[B.group][B.classes[k][z]]=B.classes[order[k]][z];
                self(self,j+1);
            } while(std::next_permutation(order.begin(),order.end()));
            for(const auto& cls:B.classes)for(int x:cls)P[B.group][x]=x;
        };
        traverse(traverse,0);
        Wide aut=times(aut_inside,aut_out);
        require(aut>0 && allocations%aut==0 && allocations/aut==requested,"incorrect orbit size");
        return requested;
    }
};

int main(int argc,char** argv) {
    if(argc!=4){std::cerr<<"usage: verify_orbit_sums REPS.txt.gz LABELS.txt SIZES.txt\n";return 2;}
    try {
        using Clock=std::chrono::steady_clock;
        const auto a=Clock::now(); Scheme s(argv[1]);Meta meta(argv[2],s);Canon co(meta);
        std::ifstream in(argv[3]);std::string magic;int reps;
        require(bool(in>>magic>>reps)&&magic=="FMMOS1"&&reps==s.rank,"invalid multiplicity metadata");
        std::vector<int> mult(s.rank);
        std::int64_t rank=0;
        Wide bound=times(s.denom,Wide(s.m)*s.n*s.p);
        for(int i=0;i<s.rank;++i) {
            int r;require(bool(in>>r)&&r>0&&r<=1000000,"invalid requested orbit length");
            mult[i]=co.orbit_size(s.terms[i],r);rank+=r;
            Wide u=times(s.terms[i].scale>=0?s.terms[i].scale:-s.terms[i].scale,r);
            for(int f=0;f<3;++f) {
                Wide v=0;
                for(auto [j,k]:s.terms[i].f[f])v+=std::abs(k);
                u=times(u,v);
            }
            require(u<=limit-bound,"orbit sum exceeds arithmetic guard");
            bound+=u;
        }
        require(!(in>>magic),"trailing multiplicities");
        const auto b=Clock::now();
        std::unordered_map<std::uint64_t,Wide> data;
        auto add=[&](int x,int y,int z,Wide v){
            std::uint64_t index=(std::uint64_t(x)*s.b+y)*s.c+z;data[index]+=v;
        };
        for(int i=0;i<s.m;++i)for(int j=0;j<s.n;++j)for(int k=0;k<s.p;++k) {
            Canon::St st{};int x=co.coordinate(0,i*s.n+j,st),y=co.coordinate(1,j*s.p+k,st),z=co.coordinate(2,k*s.m+i,st);
            add(x,y,z,-s.denom);
        }
        std::int64_t support_triples=0;
        for(int i=0;i<s.rank;++i) {
            const Term& t=s.terms[i];const Wide w=t.scale*mult[i];
            for(auto [a0,u]:t.f[0]) {
                Canon::St st{};int x=co.coordinate(0,a0,st);
                Wide wu=w*u;
                for(auto [b0,v]:t.f[1]) {
                    auto st1=st;int y=co.coordinate(1,b0,st1);Wide wuv=wu*v;
                    for(auto [c0,h]:t.f[2]) {
                        auto st2=st1;int z=co.coordinate(2,c0,st2);
                        add(x,y,z,wuv*h);++support_triples;
                    }
                }
            }
        }
        for(auto [k,v]:data)require(v==0,"coefficient-orbit sum mismatch");
        const auto c=Clock::now();
        auto time=[](auto x,auto y){return std::chrono::duration_cast<std::chrono::microseconds>(y-x).count();};
        std::cout<<"{\"term_representatives\":"<<s.rank<<",\"expanded_rank\":"<<rank<<",\"support_triples\":"<<support_triples
                 <<",\"coefficient_orbits_touched\":"<<data.size()<<",\"all_equations\":"<<std::int64_t(s.a)*s.b*s.c
                 <<",\"mismatches\":0,\"read_and_stabilizer_microseconds\":"<<time(a,b)<<",\"orbit_sum_microseconds\":"<<time(b,c)<<"}\n";
    } catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}
