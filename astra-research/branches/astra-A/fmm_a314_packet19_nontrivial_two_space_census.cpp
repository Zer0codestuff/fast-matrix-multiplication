#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <string>
#include <cstdint>
#include <chrono>
using U=uint64_t;
struct E{std::array<U,64>b{};int r=0;U red(U x)const{for(int j=63;j>=0;--j)if(b[j]&&(x>>j&1))x^=b[j];return x;}bool add(U x){x=red(x);if(!x)return false;b[63-__builtin_clzll(x)]=x;++r;return true;}};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
uint64_t hash0(U z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;z*=0x94d049bb133111ebULL;return z^(z>>31);}
int main(int argc,char**argv){
 int m,n,r,sets;std::cin>>m>>n>>r>>sets;E A;std::vector<U>S(r);for(auto&x:S){std::cin>>x;A.add(x);}if(A.r!=r)return 3;
 std::unordered_map<U,std::vector<U>> D;D.reserve(64000);
 for(int u=1;u<(1<<m);u++)for(int v=1;v<(1<<n);v++){U w=flat(u,v,n);D[A.red(w)].push_back(w);}
 E O;for(U w:D[0])O.add(w);std::vector<U>Q;std::vector<std::vector<U>>V;
 for(auto const&it:D)if(it.first)Q.push_back(it.first);std::sort(Q.begin(),Q.end());
 size_t size=1<<18,mask=size-1;std::vector<U>K(size);std::vector<int>I(size,-1);
 for(unsigned i=0;i<Q.size();i++){U x=Q[i];size_t j=hash0(x)&mask;while(K[j])j=(j+1)&mask;K[j]=x;I[j]=i;V.push_back(D[x]);}
 std::vector<std::vector<U>>W(Q.size());std::vector<U>Rep(Q.size());int prod=0;
 for(unsigned t=0;t<Q.size();t++){
    Rep[t]=O.red(V[t][0]);E E0;for(U x:V[t])E0.add(O.red(x)^Rep[t]);for(U u:E0.b)if(u)W[t].push_back(u);if(E0.r)++prod;
 }
 std::array<uint64_t,10>hist{},rank2only{};uint64_t triangles=0,productive_tri=0,beyond_internal=0,examined=0,spairs=0;E E1;double cap=argc>=2?std::stod(argv[1]):40;auto start=std::chrono::steady_clock::now();bool complete=true;
 for(unsigned i=0;i<Q.size();i++){
    if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>cap){complete=false;break;}
    U a=Q[i];for(unsigned j=i+1;j<Q.size();j++){
       U z=a^Q[j];if(z<=Q[j])continue;++examined;
       size_t s=hash0(z)&mask;while(K[s]&&K[s]!=z)s=(s+1)&mask;
       if(!K[s])continue;++triangles;unsigned k=I[s];U u=Rep[i]^Rep[j]^Rep[k];
       if(W[i].empty()&&W[j].empty()&&W[k].empty()){
          ++hist[bool(u)];if(u){++beyond_internal;++productive_tri;E1.add(u);}continue;
       }
       E T;for(unsigned r0:{i,j,k})for(U x:W[r0])T.add(x);bool p0=T.add(u);++hist[T.r];if(T.r)++productive_tri;if(p0){++beyond_internal;E1.add(u);}
    }
 }
 std::cout<<"DONE "<<complete<<" "<<Q.size()<<" "<<examined<<" "<<triangles<<" "<<productive_tri<<" "<<beyond_internal<<" "<<E1.r<<" "<<prod<<"\n";
 for(unsigned i=0;i<hist.size();i++)if(hist[i])std::cout<<"hist "<<i<<" "<<hist[i]<<"\n";
}
