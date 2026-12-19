#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <string>
#include <tuple>
#include <cstdint>
#include <chrono>
using U=uint64_t;
struct E{
 std::array<U,64>b{};U mask=0;int r=0;
 U red(U x)const{for(U t=x&mask;t;t=x&mask)x^=b[63-__builtin_clzll(t)];return x;}
 bool add(U x){x=red(x);if(!x)return false;int j=63-__builtin_clzll(x);b[j]=x;mask|=U(1)<<j;++r;return true;}
};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
uint64_t hash0(U z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;z*=0x94d049bb133111ebULL;return z^(z>>31);}
using T3=std::array<U,3>;
struct H3{size_t operator()(T3 const&x)const{return hash0(x[0]+37*x[1]+101*x[2]);}};
struct H2{size_t operator()(std::array<U,2> const&x)const{return hash0(x[0]+293*x[1]);}};
int main(int argc,char**argv){
 int m,n,r,sets;std::cin>>m>>n>>r>>sets;E A;std::vector<U>S(r);for(auto&x:S){std::cin>>x;A.add(x);}if(A.r!=r)return 3;
 std::unordered_map<U,std::vector<U>> D;D.reserve(64000);
 for(int u=1;u<(1<<m);u++)for(int v=1;v<(1<<n);v++){U w=flat(u,v,n);D[A.red(w)].push_back(w);}
 E O;for(U w:D[0])O.add(w);std::vector<U>Q;std::vector<std::vector<U>>V;
 for(auto const&it:D)if(it.first)Q.push_back(it.first);std::sort(Q.begin(),Q.end());
 size_t size=1<<18,mask=size-1;std::vector<U>K(size);std::vector<int>I(size,-1);
 for(unsigned i=0;i<Q.size();i++){U x=Q[i];size_t j=hash0(x)&mask;while(K[j])j=(j+1)&mask;K[j]=x;I[j]=i;V.push_back(D[x]);}
 auto at=[&](U x){if(!x)return -1;size_t j=hash0(x)&mask;while(K[j]&&K[j]!=x)j=(j+1)&mask;return I[j];};
 std::vector<std::vector<U>>W(Q.size());std::vector<U>Rep(Q.size());std::vector<unsigned>productive,extra2;
 for(unsigned t=0;t<Q.size();t++){
    Rep[t]=O.red(V[t][0]);E E0;for(U x:V[t])E0.add(O.red(x)^Rep[t]);for(U u:E0.b)if(u)W[t].push_back(u);if(E0.r)productive.push_back(t);if(E0.r>2){std::cout<<"INCOMPLETE: fiber extra rank exceeds 2 at "<<Q[t]<<" rank "<<E0.r<<std::endl;return 0;}if(E0.r==2)extra2.push_back(t);
 }
 auto start=std::chrono::steady_clock::now();double cap=argc>=2?std::stod(argv[1]):100;
 auto secs=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 std::vector<T3>two,tri;std::vector<std::vector<unsigned>>incident(Q.size());std::unordered_set<std::array<U,2>,H2>triset,twoset;
 auto append2=[&](U q,U w,int r0){std::array<U,3>Qu={q,w,q^w};std::sort(Qu.begin(),Qu.end());if(twoset.emplace(std::array<U,2>{Qu[0],Qu[1]}).second)two.push_back({Qu[0],Qu[1],U(r0)});};
 auto addfiber=[&](E &B,int i){if(i<0)return;B.add(Rep[i]);for(U w:W[i])B.add(w);};
 auto addincident=[&](unsigned i,unsigned j,unsigned k){incident[i].push_back(j);incident[i].push_back(k);incident[j].push_back(i);incident[j].push_back(k);incident[k].push_back(i);};
 bool complete2=true;unsigned tc=0;std::unordered_set<std::array<U,2>,H2>tri_seen;
 auto triangle=[&](U x,U y){
    if(!x||!y||x==y)return;std::array<U,3>Z={x,y,x^y};std::sort(Z.begin(),Z.end());
    int i=at(Z[0]),j=at(Z[1]),k=at(Z[2]);if(i<0||j<0||k<0)return;
    if(!tri_seen.emplace(std::array<U,2>{Z[0],Z[1]}).second)return;++tc;
    E T;addfiber(T,i);addfiber(T,j);addfiber(T,k);
    if(T.r>=3){addincident(i,j,k);tri.push_back({Z[0],Z[1],Z[2]});triset.emplace(std::array<U,2>{Z[0],Z[1]});}
    if(T.r>=4)append2(Z[0],Z[1],T.r);
 };
 // Every productive triangle with a productive fibre is found in this sparse scan.
 for(unsigned i:productive)for(U q:Q)triangle(Q[i],q);
 auto trans=[&](U a,int p,int q){U x=0;for(int i=0;i<p;i++)for(int j=0;j<q;j++)if(a>>(i*q+j)&1)x|=U(1)<<(j*p+i);return x;};
 auto rank1_decomps=[&](U s,int p,int q,bool transpose_back){
   std::vector<int>cols(q);E C;
   for(int j=0;j<q;j++){int u=0;for(int i=0;i<p;i++)u|=((s>>(i*q+j))&1)<<i;cols[j]=u;C.add(u);}
   if(C.r!=2&&C.r!=3)return;
   std::vector<int>lines{0};for(U z:C.b)if(z){int n=lines.size();for(int i=0;i<n;i++)lines.push_back(lines[i]^z);}
   for(unsigned a=1;a<lines.size();a++)for(unsigned b=a;b<lines.size();b++)for(unsigned c=b;c<lines.size();c++){
      int X[3]={lines[a],lines[b],lines[c]};E E0;for(int u:X)E0.add(u);if(E0.r!=C.r)continue;
      if(C.r==3&&(a==b||b==c))continue;
      int rows[3]={0,0,0};
      for(int j=0;j<q;j++){
         for(int g=0;g<8;g++)if((((g&1)?X[0]:0)^((g&2)?X[1]:0)^((g&4)?X[2]:0))==cols[j]){for(int k=0;k<3;k++)rows[k]|=((g>>k)&1)<<j;break;}
      }
      int p0=0;if(C.r==2){for(int g=1;g<8;g++)if((((g&1)?X[0]:0)^((g&2)?X[1]:0)^((g&4)?X[2]:0))==0){p0=g;break;}if(!p0)std::abort();}
      for(int w=0;w<(C.r==2?(1<<q):1);w++){
         int Y[3];for(int k=0;k<3;k++)Y[k]=rows[k]^((p0>>k&1)?w:0);if(!Y[0]||!Y[1]||!Y[2])continue;
         U F[3];for(int k=0;k<3;k++){U u=flat(X[k],Y[k],q);F[k]=A.red(transpose_back?trans(u,p,q):u);}
         if(F[0]^F[1]^F[2])std::abort();triangle(F[0],F[1]);
      }
   }
 };
 std::vector<U>SS{0};for(U z:S){unsigned n0=SS.size();for(unsigned i=0;i<n0;i++)SS.push_back(SS[i]^z);}
 uint64_t low_rank=0;
 for(U v:SS){
    if(!v||!O.red(v))continue;
    if(secs()>cap*.37){complete2=false;break;}
    // Rank 3: either factor basis suffices. Rank 2: at least one side has span 2 and is the known matrix span.
    E E0;for(int i=0;i<m;i++)E0.add((v>>(i*n))&((1<<n)-1));
    if(E0.r==2||E0.r==3){++low_rank;rank1_decomps(v,m,n,false);if(E0.r==2)rank1_decomps(trans(v,m,n),n,m,true);}
 }
 auto pair=[&](unsigned i,unsigned j){
    if(i==j||at(Q[i]^Q[j])>=0)return;
    E T;addfiber(T,i);addfiber(T,j);if(T.r>=4)append2(Q[i],Q[j],T.r);
 };
 for(unsigned i:extra2)for(unsigned j=0;j<Q.size();j++)pair(i,j);
 for(unsigned i:productive)for(unsigned j:productive)if(i<j)pair(i,j);
 std::sort(two.begin(),two.end(),[](auto const&a,auto const&b){return a[2]>b[2];});
 std::cout<<"base2 "<<two.size()<<" considered_triangles "<<tc<<" lowrank "<<low_rank<<" productive "<<tri.size()<<" complete "<<complete2<<" seconds "<<secs()<<std::endl;
 auto sp3=[](U a,U b,U c){std::array<U,8>Z{0,a,b,a^b,c,a^c,b^c,a^b^c};std::sort(Z.begin(),Z.end());return Z;};
 auto ranktri=[&](U a,U b){std::array<U,3>W{a,b,a^b};std::sort(W.begin(),W.end());return triset.contains(std::array<U,2>{W[0],W[1]});};
 std::unordered_set<T3,H3>G,failed;std::vector<std::array<U,8>>BIG3;std::vector<int>RANK3;uint64_t n3=0,strong3=0,fano3=0;int best3=0,best4=0;
 auto consider=[&](U a,U b,U x,int ty,E const&B0){
    if(!x||x==a||x==b||x==(a^b))return;
    ++n3;std::array<int,4>idx{};unsigned j=0;int upper=B0.r;
    for(U q:{x,x^a,x^b,x^a^b}){int i=at(q);if(i>=0){upper+=1+W[i].size();idx[j++]=i;}}
    if(upper<7)return;
    E E0=B0;for(unsigned i=0;i<j;i++)addfiber(E0,idx[i]);best3=std::max(best3,E0.r);
    if(E0.r<7)return;
    auto c=sp3(a,b,x);T3 K{c[1],c[2],c[4]};
    if(G.insert(K).second){BIG3.push_back(c);RANK3.push_back(E0.r);if(ty)++strong3;else ++fano3;}
 };
 std::unordered_map<U,std::vector<U>>paircache;paircache.reserve(4096);
 auto pairs=[&](U d)->std::vector<U>const&{
    auto r=paircache.find(d);if(r!=paircache.end())return r->second;
    std::vector<U>v;for(U q:Q)if((q^d)>q&&at(q^d)>=0)v.push_back(q);
    return paircache.emplace(d,std::move(v)).first->second;
 };
 unsigned processed2=0,processedf=0;bool complete3=true;
 for(auto const&q:two){
    if(secs()>cap*.70){complete3=false;break;}++processed2;
    U a=q[0],b=q[1],c=a^b;E B0;for(U y:{a,b,c})addfiber(B0,at(y));
    for(unsigned i:productive)consider(a,b,Q[i],1,B0);
    if(q[2]==4){
       U d=0;for(U e:{a,b,c}){int i=at(e);if(i>=0&&!W[i].empty()){d=e;break;}}if(!d)return 5;
       for(U x:pairs(d))consider(a,b,x,1,B0);
    }else if(q[2]==5){
       for(U d:{a,b,c})for(U x:pairs(d))consider(a,b,x,1,B0);
    }else{
       for(U x:Q)consider(a,b,x,1,B0);
    }
 }
 for(auto const&q:tri){
    if(secs()>cap*.79){complete3=false;break;}++processedf;
    U a=q[0],b=q[1],c=q[2];unsigned i=at(a),j=at(b),k=at(c),v=i;E B0;for(int z:{(int)i,(int)j,(int)k})addfiber(B0,z);
    if(incident[j].size()<incident[v].size())v=j;if(incident[k].size()<incident[v].size())v=k;
    for(unsigned h:incident[v]){
       U x=Q[h];if(x==a||x==b||x==c)continue;
       if(!ranktri(a,x)||!ranktri(b,x)||!ranktri(c,x))continue;
       if(!ranktri(a,x^b)||!ranktri(b,x^a)||!ranktri(c,x^a))continue;
       consider(a,b,x,0,B0);
    }
 }
 std::cout<<"base3 "<<BIG3.size()<<" strong "<<strong3<<" fano "<<fano3<<" processed2 "<<processed2<<" processed_fano "<<processedf<<" cache "<<paircache.size()<<" evaluated3 "<<n3<<" best3 "<<best3<<" complete "<<complete3<<" seconds "<<secs()<<std::endl;
 unsigned processed3=0;uint64_t n4=0;bool complete4=true;
 int target=r+4-O.r;
 int min_high=1, excess=std::max(0,7*target-90);
 if(complete2&&complete3&&best3>6)min_high=(excess+(best3-7))/(best3-6);
 if(min_high<1)min_high=1;
 std::unordered_map<T3,unsigned,H3>Index;
 std::unordered_map<std::array<U,2>,std::vector<unsigned>,H2>Adj;
 auto planes2=[](std::array<U,8>const&B){std::vector<std::array<U,2>>J;
   for(int i=1;i<8;i++)for(int j=i+1;j<8;j++)if((B[i]^B[j])>B[j])J.push_back({B[i],B[j]});return J;};
 if(min_high>1){
    Index.reserve(BIG3.size()*2);Adj.reserve(BIG3.size()*4);
    for(unsigned j=0;j<BIG3.size();j++){
       auto const&B=BIG3[j];Index[{B[1],B[2],B[4]}]=j;
       for(auto z:planes2(B))Adj[z].push_back(j);
    }
 }
 std::cout<<"min_high "<<min_high<<" adjacency "<<Adj.size()<<std::endl;
 for(auto const&B:BIG3){
    if(secs()>cap){complete4=false;break;}unsigned current=processed3++;
    E E0;for(U z:B)addfiber(E0,at(z));int need=r+4-O.r-E0.r;
    if(need<=0)return 9;
    auto ext=[&](U x){
       U a=x;for(U b:B)if(a==b)return false;++n4;
       std::array<int,8>J;unsigned t=0;int bound=E0.r;
       for(U b:B){int i=at(a^b);if(i>=0){J[t++]=i;bound+=1+W[i].size();}}
       if(bound<r+4-O.r)return false;
       E E1=E0;for(unsigned i=0;i<t;i++)addfiber(E1,J[i]);
       if(E1.r>best4){best4=E1.r;std::cout<<"improve "<<best4<<" basis";for(U u:B)std::cout<<" "<<u;std::cout<<" "<<a<<"\n";}
       if(E1.r<r+4-O.r)return false;
       E VV;std::vector<U>keep;for(U w:D[0])if(VV.add(w))keep.push_back(w);
       for(U b:B)for(U j:{b,b^a}){auto it=D.find(j);if(it!=D.end())for(U y:it->second)if(VV.add(y))keep.push_back(y);}
       if(VV.r>r+4)std::abort();for(U y:S)if(VV.red(y))std::abort();
       std::cout<<"WIN "<<keep.size()<<"\n";for(U y:keep)std::cout<<"basis "<<y<<"\n";return true;
    };
    if(min_high>1){
       auto D=planes2(B);std::sort(D.begin(),D.end(),[&](auto const&a,auto const&b){return Adj[a].size()<Adj[b].size();});
       int min_active=(min_high)/2;int local_ub=1;for(auto q:D)local_ub+=std::min(2,(int)Adj[q].size()-1);
       if(local_ub<min_high)continue;
       std::unordered_set<U>seen;seen.reserve(64);
       for(int i=0;i<8-min_active;i++)for(unsigned u:Adj[D[i]]){
          if(u<=current)continue;
          auto const&H=BIG3[u];U a=0;
          for(U h:H)if(!std::binary_search(B.begin(),B.end(),h)){a=h;break;}
          if(!a)return 10;
          for(U b:B)a=std::min(a,a^b);
          if(!seen.insert(a).second)continue;
          unsigned high=0,min_id=current;int weighted=0;
          std::array<U,16>S0{};std::array<U,4>JJ{B[1],B[2],B[4],a};
          for(int q=1;q<16;q++)S0[q]=S0[q&(q-1)]^JJ[__builtin_ctz(q)];
          for(int f=1;f<16;f++){
             std::array<U,8>P{};int k=0;
             for(int q=0;q<16;q++)if(!(__builtin_popcount(f&q)&1))P[k++]=S0[q];
             std::sort(P.begin(),P.end());auto t=Index.find({P[1],P[2],P[4]});
             if(t!=Index.end()){++high;weighted+=RANK3[t->second]-6;min_id=std::min(min_id,t->second);}
             if(min_id<current||weighted+(15-f)*(best3-6)<excess)break;
          }
          if(min_id==current&&weighted>=excess&&ext(a))return 0;
       }
       continue;
    }
    for(unsigned i:productive)if(ext(Q[i]))return 0;
    if(need>=5){
       U q=0;size_t bestn=size_t(-1);
       for(U d:B)if(d){auto it=paircache.find(d);if(it!=paircache.end()&&it->second.size()<bestn){bestn=it->second.size();q=d;}}
       if(!q){for(U d:B)if(d){int j=at(d);if(j>=0&&!W[j].empty()){q=d;break;}}}
       if(!q)q=B[1];
       for(U x:pairs(q))if(ext(x))return 0;
    }else if(need>=2){for(U d:B)if(d)for(U x:pairs(d))if(ext(x))return 0;}
    else for(U x:Q)if(ext(x))return 0;
 }
 std::cout<<"DONE "<<complete2<<" "<<complete3<<" "<<complete4<<" "<<processed3<<" "<<BIG3.size()<<" "<<n4<<" "<<best4<<" seconds "<<secs()<<std::endl;
}
