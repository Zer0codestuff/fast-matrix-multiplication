#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <unordered_set>
using U64=std::uint64_t;
struct Word{unsigned ones=0,twos=0;};
Word neg(Word u){return {u.twos,u.ones};}
Word add(Word u,Word v){return {(u.ones&~(v.ones|v.twos))|(v.ones&~(u.ones|u.twos))|(u.twos&v.twos),
    (u.twos&~(v.ones|v.twos))|(v.twos&~(u.ones|u.twos))|(u.ones&v.ones)};}
unsigned projective(Word u){unsigned nz=u.ones|u.twos;if(!nz)return 0;unsigned low=nz&-nz;if(low&u.twos)u=neg(u);return u.ones|(u.twos<<16);}
using Rec=std::pair<unsigned,U64>;
int main(){
    std::array<std::array<Word,50>,3> vals{};
    for(int t=0;t<50;t++)for(int a=0;a<3;a++)for(int v=0;v<16;v++){
        int x;if(!(std::cin>>x))return 1;x=(x%3+3)%3;
        if(x==1)vals[a][t].ones|=1u<<v; if(x==2)vals[a][t].twos|=1u<<v;
    }
    for(int a=0;a<3;a++){
        std::vector<Rec> all;std::unordered_set<U64> deps,mins;
        auto emit=[&](Word w,U64 s){auto key=projective(w);if(key)all.emplace_back(key,s);else deps.insert(s);};
        for(int i=0;i<50;i++){
            auto u=vals[a][i];U64 a1=U64{1}<<i;emit(u,a1);
            for(int j=i+1;j<50;j++){
                auto v=vals[a][j];U64 a2=a1|(U64{1}<<j);Word x[2]={add(u,v),add(u,neg(v))};
                for(auto b:x)emit(b,a2);
                for(int k=j+1;k<50;k++){
                    auto w=vals[a][k];U64 a3=a2|(U64{1}<<k);
                    for(auto b:x){emit(add(b,w),a3);emit(add(b,neg(w)),a3);}
                }
            }
        }
        std::sort(all.begin(),all.end());all.erase(std::unique(all.begin(),all.end()),all.end());
        for(unsigned i=0,j;i<all.size();i=j){
            for(j=i+1;j<all.size()&&all[j].first==all[i].first;j++){}
            for(unsigned k=i;k<j;k++)for(unsigned l=k+1;l<j;l++)
                if(!(all[k].second&all[l].second))deps.insert(all[k].second|all[l].second);
        }
        std::vector<U64> ordered(deps.begin(),deps.end());
        std::sort(ordered.begin(),ordered.end(),[](U64 u,U64 v){int a=__builtin_popcountll(u),b=__builtin_popcountll(v);return a==b?u<v:a<b;});
        for(auto s:ordered){
            bool min=true;for(U64 sub=(s-1)&s;sub;sub=(sub-1)&s)if(mins.count(sub)){min=false;break;}
            if(min){mins.insert(s);std::cout<<a<<' '<<s<<'\n';}
        }
        std::cerr<<"axis "<<a<<" decomposable "<<deps.size()<<" minimal "<<mins.size()<<'\n';
    }
}
