#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using I=__int128_t;
int main(int argc,char**argv){
 int h=stoi(argv[1]),pmin=stoi(argv[2]),pmax=stoi(argv[3]);
 if(h<1||h>96||pmin<1||pmax>500) return 2;
 vector<pair<long long,long long>> v;
 for(int b=1;b<=h;b++)for(int a=-2*h;a<=2*h;a++)if(gcd(abs(a),b)==1)v.emplace_back(a,b);
 sort(v.begin(),v.end(),[](auto u,auto v){auto key=[](auto z){auto [a,b]=z;return make_tuple(max(abs(a),b),abs(a),a,b);};return key(u)<key(v);});
 for(long long p=pmin;p<=pmax;p++){
    long long la=p+8, c0=(p+8)*(p+12), c1=2*p*p*p+56*p*p+520*p+1596,c2=8*p+60,c3=p*p*p*p+36*p*p*p+488*p*p+2940*p+6624;
    long long tested=0,positive=0,squares=0;uint64_t R=0;
    for(int i=0;i<v.size();i++)for(int j=i+1;j<v.size();j++){
      auto [a,b]=v[i];auto [c,d]=v[j];long long bd=b*d,ac=a*c,s=a*d+b*c,n=-bd+s+la*ac,t=la*bd+s-ac;
      if(!n||t*b==a*n||t*d==c*n)continue;
      long long hn=s*n+t*bd,kn=ac*n+s*t,d0=bd*n;
      if((p+7)*hn+kn+(p*p+14*p+48)*d0==0)continue;
      I N=-I(3)*p*(p+8)*(I(c0)*hn*hn+I(c1)*hn*d0-I(c2)*kn*d0+I(c3)*d0*d0);
      tested++;
      if(N<=0)continue;positive++;
      long long e=static_cast<long long>(uint64_t(N)&63);
      if(!(e==0||e==1||e==4||e==9||e==16||e==17||e==25||e==33||e==36||e==41||e==49||e==57))continue;
      I rt=I(sqrtl((long double)N));
      while(rt*rt>N)rt--;
      while((rt+1)*(rt+1)<=N)rt++;
      if(rt*rt!=N)continue;
      cout<<"YES "<<p<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n"<<flush;
      if(++squares>=12)goto done;
    }
    done: cout<<"done "<<p<<" "<<v.size()<<" "<<tested<<" "<<positive<<" "<<squares<<"\n"<<flush;
 }
}
