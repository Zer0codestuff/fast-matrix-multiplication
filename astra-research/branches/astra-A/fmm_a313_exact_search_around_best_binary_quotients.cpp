#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <string>
#include <cstdint>
using U=uint64_t;
struct Basis{
 std::array<U,64>b{};int r=0;
 U reduce(U x)const{while(x){int h=63-__builtin_clzll(x);if(!b[h])break;x^=b[h];}return x;}
 bool add(U x){x=reduce(x);if(!x)return false;b[63-__builtin_clzll(x)]=x;++r;return true;}
};
struct E{std::array<U,64>b{};int r=0;
 U red(U x)const{for(int j=63;j>=0;--j)if(b[j]&&(x>>j&1))x^=b[j];return x;}
 bool add(U x){x=red(x);if(!x)return false;b[63-__builtin_clzll(x)]=x;++r;return true;}
};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
std::vector<U> span(std::vector<U> const&b){std::vector<U>r{0};for(U v:b){unsigned z=r.size();for(unsigned i=0;i<z;i++)r.push_back(v^r[i]);}std::sort(r.begin(),r.end());return r;}
int main(){
 int m,n,r,sets;std::cin>>m>>n>>r>>sets;E A;std::vector<U>S(r);for(auto&x:S){std::cin>>x;A.add(x);}if(A.r!=r)return 3;
 std::unordered_map<U,std::vector<U>> D;D.reserve(64000);
 for(int u=1;u<(1<<m);u++)for(int v=1;v<(1<<n);v++){U w=flat(u,v,n);D[A.red(w)].push_back(w);}
 std::set<std::vector<U>> T;
 for(int p=0;p<sets;p++){
    int d;std::cin>>d;std::vector<U>L(d);for(auto&q:L)std::cin>>q;
    E Q;for(U v:L)Q.add(v);std::vector<U>L0;for(U v:Q.b)if(v)L0.push_back(v);std::vector<U>L1=span(L0);
    for(unsigned a=1;a<L1.size();a++)for(unsigned b=a+1;b<L1.size();b++)for(unsigned c=b+1;c<L1.size();c++){
       if((L1[a]^L1[b])==L1[c])continue;
       T.insert(span({L1[a],L1[b],L1[c]}));
    }
    std::cout<<"seed "<<p<<" rank "<<Q.r<<" cumulative_base3_spaces "<<T.size()<<"\n";
 }
 unsigned long long tested=0,passed_count=0;int b0=0,best=0;
 for(auto const&L:T){
    ++b0;std::unordered_set<U>seen;seen.reserve(D.size());std::vector<U>inner;E F;
    for(U q:L){auto j=D.find(q);if(j!=D.end())for(U w:j->second)if(F.add(w))inner.push_back(w);}
    std::vector<std::vector<U> const*>groups;
    for(auto const&it:D){
       U x=it.first,q0=x;
       for(U y:L)q0=std::min(q0,x^y);
       if(!q0||!seen.insert(q0).second)continue;
       ++tested;int count=inner.size();groups.clear();
       for(U y:L){auto h=D.find(q0^y);if(h!=D.end()){count+=h->second.size();groups.push_back(&h->second);}}
       if(count<r)continue;
       ++passed_count;E K=F,Q;
       for(U x:inner)Q.add(A.red(x));
       std::vector<U>keep=inner;
       for(auto*g:groups)for(U x:*g){Q.add(A.red(x));if(K.add(x))keep.push_back(x);}
       if(K.r-Q.r>best){best=K.r-Q.r;std::cout<<"improve "<<best<<" "<<K.r<<" "<<Q.r;for(U u:L)std::cout<<" "<<u;std::cout<<" "<<q0<<"\n";}
       if(K.r-Q.r!=r)continue;
       if(K.r>r+4)return 4;
       for(U s:S)if(K.red(s))return 5;
       std::cout<<"WIN "<<b0<<" "<<K.r<<" "<<Q.r<<" "<<tested<<"\n";
       std::cout<<"space";for(U u:L)std::cout<<" "<<u;std::cout<<" "<<q0<<"\n";
       for(U u:keep)std::cout<<"basis "<<u<<"\n";
       return 0;
    }
 }
 std::cout<<"DONE "<<T.size()<<" "<<tested<<" "<<passed_count<<" "<<best<<"\n";
}
