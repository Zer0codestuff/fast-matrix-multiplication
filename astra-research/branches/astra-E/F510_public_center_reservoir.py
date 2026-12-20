from pathlib import Path
src=Path('F509_orly74_exact_dyad_plus_walk.cpp').read_text()
src=src.replace('#include <tuple>','#include <tuple>\n#include <unordered_set>')
p=src.index('long long tested')
src=src[:p]+'''uint64_t mix(uint64_t a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;a^=a>>31;return a;}
uint64_t sig(const std::vector<P>&A){uint64_t u=0,v=0;for(auto&t:A){auto g=int(t.z[0].g)*t.z[1].g*t.z[2].g;uint64_t h=mix(t.z[0].h)^mix(t.z[1].h+137)^mix(t.z[2].h+485)^mix(g+7121);u+=h;v^=mix(h);}return mix(u)^mix(v);}
'''+src[p:]
src=src.replace('long long visits[128]={},pl=0,fl=0;', '''long long visits[128]={},pl=0,fl=0;std::array<std::vector<std::vector<P>>,2>E;std::unordered_set<uint64_t> seen;long long saved[2]={};int prev=-1;
 auto pick=[&](){int j=ri(4);if(j<2&&!E[j].empty())return E[j][ri(E[j].size())];return pool[ri(pool.size())];};''')
src=src.replace('++visits[r];if(z%29', '''if(r>=74&&r<=75&&(r<prev||z%113==0)){int j=r-74;if(seen.insert(sig(v)).second){++saved[j];if(E[j].size()<128)E[j].push_back(v);else E[j][ri(128)]=v;}}
  ++visits[r];prev=r;if(z%29''')
src=src.replace('v=pool[ri(pool.size())];r=v.size();','v=pick();r=v.size();')
src=src.replace('else v=pool[ri(pool.size())];','else v=pick();')
src=src.replace('<<" visits";','<<" saved "<<saved[0]<<"/"<<saved[1]<<" visits";')
Path('F510_orly74_public_center_reservoir.cpp').write_text(src)
