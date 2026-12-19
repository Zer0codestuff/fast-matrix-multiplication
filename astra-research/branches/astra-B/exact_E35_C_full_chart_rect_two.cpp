// Exact complete support pricing for one B row and a C rectangle with
// identical long-axis suffix index set. Enumerate missing/kept short side
// subsets; do subset-zeta counting of the union of B/C vanishing events.
#include <vector>
#include <fstream>
#include <iostream>
#include <cstdint>
#include <string>
#include <stdexcept>
#include <algorithm>
using namespace std; using U=uint32_t;
struct Term{U b,c,cs;bool bvalid;};
int main(int argc,char**argv){
 if(argc!=3)return 1;ifstream f(argv[1]);int a,b,c,n;if(!(f>>a>>b>>c>>n)||c>22||a>30)throw runtime_error("invalid header");
 int q;for(int i=0;i<a+c;i++)f>>q;
 U mb=0;int bRow=-1;
 for(int i=0;i<b;i++){U u;f>>u;if(u){if(bRow!=-1)throw runtime_error("multi B rows");mb=u;bRow=i;}}
 U cml=0,cms=0;
 for(int i=0;i<c;i++){U u;f>>u;if(u){if(cms&&cms!=u)throw runtime_error("not rect");cms=u;cml|=U(1)<<i;}}
 if(cml!=mb||!cms||!mb)throw runtime_error("different/empty long masks");
 vector<Term> T(n);U full=(U(1)<<a)-1, all=(U(1)<<c)-1;
 for(auto&z:T){int d,p;U m;f>>d;z.bvalid=true;while(d--){f>>p>>m;if(p!=bRow)z.bvalid=false;z.b|=m;}f>>d;while(d--){f>>p>>m;z.c|=U(1)<<p;z.cs|=m;}if(!z.c||!z.cs||!z.b)throw runtime_error("missing nonzero factor");}
 int high=-1; U bestS=0,bestL=0;long long combos=0,all_best=0;int sz=__builtin_popcount(mb);vector<int> price(all+1),Bbase(all+1);vector<U>L;
 for(U m=0;m<=all;m++)if(__builtin_popcount(m)==sz)L.push_back(m);
 for(auto &t:T)if(t.bvalid)Bbase[t.b]++;
 int W=__builtin_popcount(cms); U xs=(U(1)<<W)-1;
 for(;xs<=full;){
   price=Bbase;
   for(auto&t:T)if(!(t.cs&~xs)){price[t.c]++;if(t.bvalid)price[t.b|t.c]--;}
   for(U h=1;h<=all;h*=2)for(U p=0;p<=all;p+=2*h)for(U w=p;w<p+h;w++)price[h+w]+=price[w];
   for(U m:L){int z=price[m];if(z>high){high=z;bestS=xs;bestL=m;all_best=0;cerr<<"rank "<<n-high<<" short "<<xs<<" long "<<m<<endl;}if(z==high)all_best++;}
   U smallest=xs&-xs,ripple=xs+smallest;xs=ripple+(((xs^ripple)>>2)/smallest); combos++;
 }
 ofstream out(argv[2]);out<<"{\"rank\":"<<n-high<<",\"score\":"<<high<<",\"explored_short\":"<<combos<<",\"explored_long\":"<<L.size()<<",\"optimal_order_subset_count\":"<<all_best;
 auto order=[&](string k,int d,U set,U phys){vector<int>I,J;for(int i=0;i<d;i++)((set>>i)&1?J:I).push_back(i);int l=0,r=0;out<<",\""<<k<<"\":[";for(int i=0;i<d;i++){if(i)out<<",";out<<(((phys>>i)&1)?J[r++]:I[l++]);}out<<"]";};
 order("order_short",a,bestS,cms);order("order_long",c,bestL,cml);out<<"}\n";
}
