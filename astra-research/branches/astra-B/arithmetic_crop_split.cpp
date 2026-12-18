#include <tuple>

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
struct Leaf{array<int,3>s;I r,S;int kind;string tag;};
struct Cell{I cost,r,S;int how,axis,at;};
struct Shape{int a,b,c;};
bool better(const Cell&a,const Cell&b){return tie(a.cost,a.r,a.S)<tie(b.cost,b.r,b.S);}
int main(int argc,char**argv){
    const int N=argc>1?atoi(argv[1]):128;const int B=argc>2?atoi(argv[2]):3;const int W=2*B-1;const I INF=(I)1<<60;
    int S0;cin>>S0;vector<Leaf> leaf(S0);
    for(auto& L:leaf){cin>>L.s[0]>>L.s[1]>>L.s[2]>>L.r>>L.S>>L.kind>>L.tag;sort(L.s.begin(),L.s.end());}
    auto idx=[](int a,int b,int c){return (size_t(c-1)*c*(c+1))/6 + (size_t(b-1)*b)/2 + a-1;};
    const size_t count=(size_t(N)*(N+1)*(N+2))/6;
    auto sortidx=[&](int a,int b,int c){if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);return idx(a,b,c);};
    auto close=[&](bool augment){
        vector<Cell>T(count,{INF,INF,INF,-1,-1,-1});
        for(int i=0;i<S0;++i){
            auto& L=leaf[i];if(L.s[2]>N||(!augment&&L.kind))continue;
            Cell q={L.r*W+L.S,L.r,L.S,i,-1,-1};auto j=idx(L.s[0],L.s[1],L.s[2]);if(better(q,T[j]))T[j]=q;
        }
        // Every direct leaf can be cropped to any componentwise smaller
        // sorted shape; the crop still pays the original normalized bound.
        for(int a=N;a>=1;--a)for(int b=N;b>=a;--b)for(int c=N;c>=b;--c){
            Cell& q=T[idx(a,b,c)];
            if(a<b&&better(T[idx(a+1,b,c)],q))q=T[idx(a+1,b,c)];
            if(b<c&&better(T[idx(a,b+1,c)],q))q=T[idx(a,b+1,c)];
            if(c<N&&better(T[idx(a,b,c+1)],q))q=T[idx(a,b,c+1)];
        }
        for(int a=1;a<=N;++a)for(int b=a;b<=N;++b)for(int c=b;c<=N;++c){
            Cell& best=T[idx(a,b,c)];I r=I(a)*b*c;Cell cls={2LL*B*r,r,r,-1,-1,-1};if(better(cls,best))best=cls;
            array<int,3>s={a,b,c};
            for(int j=0;j<3;++j)for(int z=1;z*2<=s[j];++z){
                auto U=s,V=s;U[j]=z;V[j]-=z;
                auto& h=T[sortidx(U[0],U[1],U[2])];auto& l=T[sortidx(V[0],V[1],V[2])];
                Cell x={h.cost+l.cost,h.r+l.r,h.S+l.S,-2,j,z};
                if(better(x,best))best=x;
            }
        }
        return T;
    };
    auto A=close(false),D=close(true);I num=0,total=0;vector<array<I,4>> top;
    for(int a=1;a<=N;++a)for(int b=a;b<=N;++b)for(int c=b;c<=N;++c){
        const auto i=idx(a,b,c);auto x=A[i],y=D[i];if(y.cost<x.cost){++num;total+=x.cost-y.cost;top.push_back({x.cost-y.cost,a,b,c});}
    }
    sort(top.begin(),top.end(),greater<>());cout<<"SUMMARY "<<N<<" "<<B<<" "<<num<<" "<<total<<"\n";
    for(size_t j=0;j<min<size_t>(20,top.size());++j){
       auto [delta,a,b,c]=top[j];auto t=D[idx(a,b,c)];auto q=A[idx(a,b,c)];
       cout<<"TOP "<<a<<" "<<b<<" "<<c<<" "<<delta<<" "<<t.cost<<" "<<q.cost<<" "<<t.r<<" "<<t.S-a*c<<"\n";
    }
    vector<array<I,4>> gap;
    for(int i=0;i<S0;++i){
        auto &L=leaf[i];if(!L.kind||L.s[2]>N)continue;
        I current=L.r*W+L.S, ref=A[idx(L.s[0],L.s[1],L.s[2])].cost;
        gap.push_back({(1000000000LL*(current-ref))/ref,current-ref,i,ref});
    }
    sort(gap.begin(),gap.end());
    for(size_t j=0;j<min<size_t>(50,gap.size());++j){
        auto [ratio,delta,i,ref]=gap[j];
        const auto &L=leaf[i];
        cout<<"SEEDGAP "<<L.tag<<" "<<delta<<" "<<ref<<" "<<ratio<<"\n";
    }
    int nq;cin>>nq;
    auto witness=[&](auto&& self,int a,int b,int c)->void{
        array<int,3>s={a,b,c};sort(s.begin(),s.end());
        auto x=D[idx(s[0],s[1],s[2])];
        if(x.how==-1){cout<<"CLASSIC "<<s[0]<<" "<<s[1]<<" "<<s[2]<<"\n";return;}
        if(x.how>=0){cout<<"SEED "<<s[0]<<" "<<s[1]<<" "<<s[2]<<" "<<leaf[x.how].tag<<"\n";return;}
        auto u=s,v=s;u[x.axis]=x.at;v[x.axis]-=x.at;
        cout<<"SPLIT "<<s[0]<<" "<<s[1]<<" "<<s[2]<<" "<<x.axis<<" "<<x.at<<"\n";
        self(self,u[0],u[1],u[2]);self(self,v[0],v[1],v[2]);
    };
    while(nq--){int a,b,c;cin>>a>>b>>c;if(max({a,b,c})>N)continue;auto j=sortidx(a,b,c);auto x=D[j],y=A[j];
        cout<<"QUERY "<<a<<" "<<b<<" "<<c<<" "<<x.r<<" "<<x.S-a*c<<" "<<x.cost<<" "<<y.cost<<"\n";
        witness(witness,a,b,c);cout<<"END\n";
    }
}
