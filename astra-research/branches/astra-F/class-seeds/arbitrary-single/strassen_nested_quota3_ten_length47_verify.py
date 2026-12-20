#!/usr/bin/env python3
"""Check all ten-exterior twelve-slot candidates against exact local joins."""
from pathlib import Path
from collections import Counter
import json,re
C=json.load(open('strassen_nested_quota3_ten_full_codes_m0.json'))['orbits']
assert len(C)==28
G=json.load(open('strassen_nested_quota3_ten_d6_distance_augmented_m0.json'))
A={i:(f,w,Q) for s,i,f,w,B,Q,h in G if s==12}
def regular(path):
 return [list(map(int,l.split())) for l in open(path)]
D=regular('strassen_nested_quota3_corrected_geometry_d7_s12_distance_m0.txt')
assert len(D)==999 and sum(t[7] for t in D)==213732
assert len(A)==317 and sum(u[1] for u in A.values())==60183
def validates(d,ty):
 st=f'strassen_nested_quota3_ten_d{d}_s12_{ty}'
 expected={}
 raw=Path(st+'.raw')
 for l in raw.open():
  if not l.startswith('profile '):continue
  t=list(map(int,l.split()[1:]));assert len(t)==(9 if d==7 else 11)
  key=tuple(t[:-1]);assert key not in expected
  expected[key]=t[-1]
 ans=set()
 for l in Path(st+'.out').open():
  m=re.match('result (.*) options (\\d+) cap 0 complete 1 '+ty+' 0 raw_coset ',l);assert m,l
  key=tuple(map(int,m[1].split()));assert key not in ans and expected[key]==int(m[2])
  ans.add(key)
 assert ans==set(expected)
 return ans
Z={(d,p):validates(d,p) for d in (6,7) for p in ('center','line')}
P='strassen_nested_quota3_ten_d6_s12_triples_m0'
N={};E=Counter()
for l in open(P+'.txt'):
 t=l.split()
 if t[0]=='profile':f=tuple(map(int,t[1:-1]));N[f]=[int(t[-1]),0]
 elif t[0]=='triple':N[f][1]+=1;E[tuple(map(int,t[1:3]))]+=1
 else:raise ValueError(t)
assert len(N)==9 and all(a==b and a>0 for a,b in N.values())
Q=Counter(tuple(map(int,l.split()[:2])) for l in open(P+'_atlas.txt'))
W={}
for l in open(P+'_atlas.log'):
 if not l.startswith('anchor '):continue
 t=l.split();assert t[-2:]==['complete','1']
 W[tuple(map(int,t[1:3]))]=int(t[t.index('distinct')+1])
assert E.keys()==Q.keys()==W.keys() and Q==W
cert={};opt=Counter()
for l in open(P+'_bridge.txt'):
 t=l.split()
 if t[0]=='profile':k=tuple(map(int,t[1:]));assert k in N
 elif t[0]=='option':assert int(t[5])==2 and int(t[8])==0;opt[k]+=1
 elif t[0]=='histogram':
  assert t[1]==f'2:{N[k][0]}' and t[2:4]==['incomplete','0']
  cert[k]=int(t[-1])
 else:raise ValueError(t)
assert cert.keys()==N.keys() and all(opt[k]==N[k][0] for k in cert)
counts=Counter();weight=Counter();total=Counter()
for d in (6,7):
 for i,a,w,m,nn in regular(f'strassen_nested_quota3_ten_d{d}_s12_embeddings_m0.txt'):
  if d==7:
   assert w==D[i][-1] and a==0;k=tuple(D[i])
  else:
   f,wa,ext=A[i];assert w==wa;k=tuple((*f,w,i,ext[a]))
  for c in range(28):
   if not m>>c&1:continue
   total[d]+=1
   occ=Counter(C[c]['quotient'])
   if max(occ.values())==3:
    assert len(occ)>=5 and k in cert
    reason='triple'
   elif c in (24,25) and k in Z[d,'line']:
    assert all(occ[t]>=2 for t in (1,2,3));reason='line'
   else:
    assert c in (24,26,27) and k in Z[d,'center']
    a0,b0=(1,4) if c==24 else (1,2)
    assert occ[a0]>=2 and occ[b0]>=2 and occ[a0^b0]==1
    reason='center'
   counts[d,reason]+=1;weight[d,reason]+=w
assert total=={6:423,7:8}
O={'verified_code_cells':dict(total),'by_reason':{str(k):v for k,v in counts.items()},'by_weight':{str(k):v for k,v in weight.items()},'triple_graph_edges':sum(cert.values()),'triple_trials':sum(opt.values()),'triple_anchors':len(E),'exact_rank3_atlas_count':sum(Q.values()),'unresolved':0}
Path('strassen_nested_quota3_ten_length47_verify_m0.json').write_text(json.dumps(O,indent=2)+'\n')
print(O)
