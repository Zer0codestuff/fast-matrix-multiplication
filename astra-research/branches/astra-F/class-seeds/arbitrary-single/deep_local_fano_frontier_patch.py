#!/usr/bin/env python3
from pathlib import Path
H=Path(__file__).resolve().parent
s=(H/'deep_local_fano_lowrank.cpp').read_text()
s=s.replace('if(z>W[j] && std::binary_search(W.begin()+j+1,W.begin()+count,z))return;','''if(z>W[j] && std::binary_search(W.begin()+j+1,W.begin()+count,z)){
    if(!has_ambient || really_heavy[H.get(W[i])] || really_heavy[H.get(W[j])] || really_heavy[H.get(z)])return;
   }''')
s=s.replace(' Lines=lowrank_lines(P);',''' if(has_ambient){
  for(unsigned i=1;i<n;i++)if(really_heavy[i])
   for(unsigned j=1;j<n;j++)if(i!=j){
    const unsigned k=H.get(Q[i]^Q[j]);if(k<=j)continue;
    std::array<unsigned,3> a{i,j,k};std::sort(a.begin(),a.end());
    if(i!=a[0] && (really_heavy[a[0]] || (i==a[2] && really_heavy[a[1]])))continue;
    Lines.push_back(a);
   }
  std::sort(Lines.begin(),Lines.end());
  std::cerr<<"heavy quotient lines "<<Lines.size()<<"\\\\n";
 }else Lines=lowrank_lines(P);
'''.replace('\\\\n','\\n'))
s=s.replace('  if(!std::binary_search(Lines.begin(),Lines.end(),std::array<unsigned,3>{i,j,k}))std::abort();',
'''  if(has_ambient && !really_heavy[i] && !really_heavy[j] && !really_heavy[k])continue;
  if(!std::binary_search(Lines.begin(),Lines.end(),std::array<unsigned,3>{i,j,k}))std::abort();''')
s=s.replace('const bool needs_heavy=base+4<want;', 'const bool needs_heavy=base+4<want && !has_ambient;')
s=s.replace('''  for(unsigned d=0;d<3;d++)for(unsigned h:adjacency[ss[d]]){
   U w=Q[h];if(w==x||w==y||w==z)continue;
   if(d>0 && H.get(w^Q[ss[0]]))continue;
   if(d>1 && H.get(w^Q[ss[1]]))continue;
   unsigned p=H.get(w^x),q=H.get(w^y),r=H.get(w^z);
   auto smaller=[&](unsigned j){return j && j<h && (!needs_heavy || L[j]>=2);};
''','''  auto linked=[&](unsigned h,unsigned j)->bool{
   const unsigned p=H.get(Q[h]^Q[j]);if(!p)return false;
   return !has_ambient || really_heavy[h] || really_heavy[j] || really_heavy[p];
  };
  auto available=[&](unsigned h)->bool{
   return linked(h,i)||linked(h,j)||linked(h,k);
  };
  for(unsigned d=0;d<3;d++)for(unsigned h:adjacency[ss[d]]){
   U w=Q[h];if(w==x||w==y||w==z)continue;
   if(d>0 && linked(h,ss[0]))continue;
   if(d>1 && linked(h,ss[1]))continue;
   unsigned p=H.get(w^x),q=H.get(w^y),r=H.get(w^z);
   auto smaller=[&](unsigned j){return j && j<h && (!needs_heavy || L[j]>=2) && (!has_ambient || available(j));};
''')
(H/'deep_local_fano_frontier.cpp').write_text(s)
