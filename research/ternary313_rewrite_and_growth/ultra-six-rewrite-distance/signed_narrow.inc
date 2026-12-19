// Shared signed-circuit index. Keys concatenate up to seven 9-bit labels.
struct Ex {u64 key;int next;uint16_t label;uint8_t mode;};
vector<Ex> ex;vector<int> exhead(1u<<21,-1);
unordered_map<u64,int,Hash> native;
void addsigned(const Set&s,int a){
 native[pack(s)] |= 1<<a;
 for(int omit=0;omit<s.n;omit++){
  u64 key=0;for(int j=0;j<s.n;j++)if(j!=omit)key=key*512+s.v[j]+1;
  auto h=mix(key)&(exhead.size()-1);
  ex.push_back({key,exhead[h],uint16_t(s.v[omit]),uint8_t(a)});exhead[h]=int(ex.size())-1;
 }
}
struct Hit{u64 key=0;unsigned m[3]{};};
vector<Hit> mem(1u<<18);u64 choose8[314][9];
void prepare_signed(){for(int i=0;i<314;i++){choose8[i][0]=1;for(int k=1;k<=8&&k<=i;k++)choose8[i][k]=i?choose8[i-1][k-1]+choose8[i-1][k]:0;}}
unsigned dep(int a,const Set&s){
 u64 z=1;for(int i=0;i<s.n;i++)z+=choose8[s.v[i]][i+1];z=9*z+s.n;
 auto &p=mem[mix(z)&(mem.size()-1)];if(p.key!=z){
  p.key=z;for(int j=0;j<3;j++)p.m[j]=0;array<u64,256> keys{};int f=(1<<s.n)-1;
  for(int j=1;j<=f;j++){int h=31-__builtin_clz(unsigned(j));keys[j]=keys[j^(1<<h)]*512+s.v[h]+1;
   int size=__builtin_popcount(unsigned(j));if(size<2||size>7)continue;
   auto it=native.find(keys[j]);if(it!=native.end())for(int k=0;k<3;k++)if(it->second>>k&1)p.m[k]|=j;
  }
 }
 return p.m[a];
}
void extras(const Set&s,array<u64,5> *bits){
 array<u64,128> ks{};
 for(int j=1;j<127;j++){
  int h=31-__builtin_clz(unsigned(j));u64 z=ks[j^(1<<h)]*512+s.v[h]+1;ks[j]=z;
  for(int p=exhead[mix(z)&(exhead.size()-1)];p>=0;p=ex[p].next)if(ex[p].key==z)bits[ex[p].mode][ex[p].label/64]|=1ull<<(ex[p].label%64);
 }
}
