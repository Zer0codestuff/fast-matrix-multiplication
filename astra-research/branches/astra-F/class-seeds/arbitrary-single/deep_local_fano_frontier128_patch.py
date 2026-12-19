#!/usr/bin/env python3
from pathlib import Path
H=Path(__file__).resolve().parent
s=(H/'deep_local_fano_frontier.cpp').read_text()
s=s.replace('using U=uint64_t;','''using U=__uint128_t;
static unsigned lead(U v){
 const uint64_t hi=uint64_t(v>>64);
 return hi?127-__builtin_clzll(hi):63-__builtin_clzll(uint64_t(v));
}
static uint64_t mix(U v){
 uint64_t a=uint64_t(v)^(uint64_t(v>>64)*0xa0761d6478bd642fULL);
 a^=a>>23;a*=0x2127599bf4325c37ULL;a^=a>>47;
 return a;
}
static U read128(){
 std::string x;std::cin>>x;U a=0;
 for(char d:x){if(d<'0'||d>'9')std::abort();a=a*10+unsigned(d-'0');}
 return a;
}''')
s=s.replace('static constexpr unsigned sz=1<<17;','static constexpr unsigned sz=1<<20;')
s=s.replace('static unsigned h(U a){a^=a>>23;a*=0x2127599bf4325c37ULL;a^=a>>47;return a&(sz-1);}','static unsigned h(U a){return mix(a)&(sz-1);}')
s=s.replace('U c=0xd65aa8bcf323ULL;for(U x:A)c=(c^x)*0x9e3779b97f4a7c15ULL;return c;', 'uint64_t c=0xd65aa8bcf323ULL;for(U x:A)c=(c^mix(x))*0x9e3779b97f4a7c15ULL;return c;')
s=s.replace('U p[64]={};unsigned track[64]={};','U p[128]={};unsigned track[128]={};')
s=s.replace('int j=63-__builtin_clzll(v);','int j=lead(v);').replace('for(int j=63;j>=0;--j)','for(int j=127;j>=0;--j)')
s=s.replace('std::array<U,8> T;','std::array<U,10> T;')
s=s.replace('if(ra>8||rb>8||ra<5||rb<5||mode>2||rc+3!=want)return 3;', 'if(!has_ambient||ra>9||rb>9||ra<5||rb<5||mode>2||rc>9||rc+3!=want)return 3;')
s=s.replace('U x;std::cin>>x;if(!ambient.put(x,0))std::abort();','U x=read128();if(!ambient.put(x,0))std::abort();')
(H/'deep_local_fano_frontier128.cpp').write_text(s)
