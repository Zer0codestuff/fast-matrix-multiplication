#include <array>
#include <iostream>
#include <vector>
#include <map>
#include <algorithm>
#include <cstdint>
#include <string>
#include <set>
#include <chrono>
using U=__uint128_t;
U rd(std::string s){U x=0;for(char c:s)x=(x<<4)+(c>='a'?c-'a'+10:c-'0');return x;}
std::string hs(U x){if(!x)return "0";std::string s;while(x){s+="0123456789abcdef"[unsigned(x&15)];x>>=4;}std::reverse(s.begin(),s.end());return s;}
struct L{std::array<U,128>p{};std::vector<U> v;bool add(U x){for(int i=127;i>=0;i--)if((x>>i)&1){if(!p[i]){p[i]=x;v.push_back(x);return true;}x^=p[i];}return false;}U rem(U x)const{for(int i=127;i>=0;i--)if(p[i]&&((x>>i)&1))x^=p[i];return x;}unsigned rank()const{return v.size();}};
int a,b,whole=0;std::chrono::steady_clock::time_point end;
int rmax(U w,int k,int*rows=nullptr,int*cs=nullptr){
 int r=0,rows0[3]={},cols0[3]={},h[16]={};unsigned m=(1<<b)-1;
 for(int i=0;i<a;i++){
    unsigned x=(w>>(i*b))&m;unsigned y=x;
    while(x){int j=31-__builtin_clz(x);if(!h[j]){if(r==k)return k+1;h[j]=x;rows0[r]=y;cols0[r]=j;r++;break;}x^=h[j];}
 }
 if(rows){for(int j=0;j<r;j++){rows[j]=rows0[j];cs[j]=0;for(int i=0;i<a;i++)cs[j]|=((w>>(i*b+cols0[j]))&1)<<i;}}
 return r;
}
U mat(int x,int y){U w=0;for(int i=0;i<a;i++)if((x>>i)&1)w|=U(y)<<(i*b);return w;}
std::vector<U> span(const L&E){std::vector<U>A={0};for(U z:E.v){unsigned n=A.size();for(unsigned i=0;i<n;i++)A.push_back(A[i]^z);}return A;}
void split(U z,std::vector<U>&out,bool ranks1){
 int r[3]={},c[3]={};int n=rmax(z,2,r,c);if(n==2){
     r[2]=r[0]^r[1];c[2]=c[0]^c[1];std::array<U,9>T{};for(int i=0;i<3;i++)for(int j=0;j<3;j++)T[i*3+j]=mat(c[i],r[j]);
     for(U x:T){U y=x^z;if(x<y&&std::find(T.begin(),T.end(),y)!=T.end())out.push_back(x);}
 }else if(n==1&&ranks1){
     for(int j=1;j<(1<<b);j++){if(j==r[0])continue;U x=mat(c[0],j);if(x<(x^z))out.push_back(x);}
     for(int i=1;i<(1<<a);i++){if(i==c[0])continue;U x=mat(i,r[0]);if(x<(x^z))out.push_back(x);}
 }
}
struct S{L E,R;std::vector<U>C;std::map<U,L>F;unsigned r1=0,r2=0;
 S(const L&e):E(e){C=span(E);for(U q:C)if(rmax(q,1)==1){R.add(q);++r1;}
    std::set<U>Q;std::vector<U>B;
    for(U q:C)if(E.rank()&&R.rem(q)){
       B.clear();split(q,B,false);if(B.empty())continue;++r2;
       for(U p:B){U h=E.rem(p);if(!h)std::exit(5);Q.insert(h);}
    }
    for(U q:Q)F[q]=fiber(q);
 }
 L fiber(U q)const{
    L H;for(U y:C){U z=q^y;if(rmax(z,1)==1)H.add(R.rem(z));}return H;
 }
};
void verify(const S&A,U q,U z,int target,unsigned&bound,unsigned&count,unsigned&passes){
 L M;
 for(U x:{q,z,q^z}){
    auto f=A.F.find(x);if(f==A.F.end()){L B=A.fiber(x);for(U y:B.v)M.add(y);}
    else for(U y:f->second.v)M.add(y);
 }
 ++count;unsigned r=M.rank()+A.R.rank();bound=std::max(bound,r);
 if(r>=unsigned(target)){if(whole<6)std::cout<<"pass "<<hs(q)<<" "<<hs(z)<<" "<<r<<"\n";++passes;++whole;}
}
void solve2(const S&A,int target){
 unsigned maxd=1;for(auto&f:A.F)maxd=std::max(maxd,f.second.rank());
 unsigned defect=target-A.R.rank();
 if(A.R.rank()>=A.E.rank()){std::cout<<"low 0 "<<A.R.rank()<<"\n";++whole;}
 if(maxd>=A.E.rank()+1-A.R.rank()){
    for(auto&f:A.F)if(f.second.rank()+A.R.rank()>=A.E.rank()+1){std::cout<<"low 1 "<<hs(f.first)<<" "<<f.second.rank()+A.R.rank()<<"\n";++whole;}
    if(A.E.rank()+1-A.R.rank()<=1){std::cout<<"not-covered-low-one\n";std::exit(6);}
 }
 unsigned count=0,passes=0,mx=0;
 if(defect<=3){std::cout<<"not-covered-two\n";std::exit(7);}
 for(auto&f:A.F){
    unsigned d=f.second.rank();U q=f.first;
    if(d+2*maxd<defect)continue;
    for(auto&g:A.F){
       if(q==g.first||d+g.second.rank()+maxd<defect)continue;
       U z=q^g.first;auto t=A.F.find(z);unsigned c=t==A.F.end()?1:t->second.rank();
       if(d+g.second.rank()+c<defect)continue;
       verify(A,q,g.first,target,mx,count,passes);
    }
    if(d+2<defect)continue;
    std::set<U>found;std::vector<U>R;
    for(U t:A.C){
       R.clear();split(t^q,R,true);
       for(U x:R){U z=A.E.rem(x);if(!z||z==q)continue;U k=z^q;z=std::min(z,k);
          if(A.F.count(z)||A.F.count(z^q))continue;
          found.insert(z);
       }
    }
    for(U z:found)verify(A,q,z,target,mx,count,passes);
 }
 std::cout<<"two "<<A.E.rank()<<" "<<A.R.rank()<<" "<<A.F.size()<<" "<<A.r2<<" "<<count<<" "<<passes<<" "<<mx<<"\n";
}
int main(){
 int n,budget;std::cin>>a>>b>>n>>budget;if(a*b>128||a>12||b>12)return 2;
 L A;for(int i=0;i<n;i++){std::string s;std::cin>>s;A.add(rd(s));}
 end=std::chrono::steady_clock::now()+std::chrono::seconds(70);
 S E(A);std::cout<<"base "<<A.rank()<<" "<<E.R.rank()<<" "<<E.F.size()<<" "<<E.r2<<" "<<E.r1<<"\n";
 if(budget-A.rank()==2)solve2(E,budget);
 else if(budget-A.rank()==3&&budget-E.R.rank()>7){
    solve2(E,budget-1);
    for(auto&x:E.F){
      if(std::chrono::steady_clock::now()>=end){std::cout<<"timeout\n";return 0;}
      L B=A;B.add(x.first); S E1(B);std::cout<<"contract "<<hs(x.first)<<"\n";solve2(E1,budget);
    }
 }else {std::cout<<"not-covered\n";return 0;}
 std::cout<<"end "<<whole<<"\n";
}
