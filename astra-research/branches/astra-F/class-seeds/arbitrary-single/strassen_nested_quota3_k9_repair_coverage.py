#!/usr/bin/env python3
"""Independent exact coverage of the missed full-rank footprint sector."""
from pathlib import Path
from collections import Counter
import json,re
R=Path('census-q3-k9-repair')
T=json.loads((R/'strassen_nested_quota3_nine_d6_filtered_geometry_m0.json').read_text())['orbits']
X={tuple(f):(i,w) for i,f,w,d,s in T}
assert len(X)==888 and sum(w for i,w in X.values())==187758
S={i:j for i,j,w in (map(int,l.split()) for l in (R/'strassen_nested_quota3_nine_d6_center_swap_m0.txt').open())}
assert set(S)==set(range(888)) and all(S[S[i]]==i and T[i][2]==T[S[i]][2] for i in S)
Z={(i,c):w for i,w,c,m,y in (map(int,l.split()) for l in (R/'strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_m0.txt').open()) if y and 48<=c<=53}
assert len(Z)==1220 and all(T[i][2]==w for (i,c),w in Z.items())
V={}
for mode in ('center','line'):
 A=set();P=set()
 for phase in (mode,mode+'_stereo'):
  for p in (R/phase).glob('*.out'):
   stem=p.with_suffix('')
   F={tuple(map(int,l.split()[1:8])):int(l.split()[8]) for l in stem.with_suffix('.raw').open() if l.startswith('profile ')}
   for l in p.open():
    if not l.endswith('\n'):continue
    m=re.match(r'result (.*) options (\d+) cap 0 complete 1 '+mode+r' ([01]) raw_coset ',l)
    if m is None:continue
    *f,w=map(int,m[1].split());f=tuple(f)
    i,v=X[f];assert F[f]==v==w
    if m[3]=='0':A.add(i)
    else:P.add(i)
 assert not A&P
 V[mode]=A
 print(mode,'direct exact negative footprints',len(A),'positives pending',len(P))
M={};openA=[];N=Counter()
for (i,c),w in sorted(Z.items()):
 j=S[i]
 if (j,c) not in Z:r='paired low words'
 elif c in (48,49) and (i in V['line'] or j in V['line']):r='line'
 elif c in (48,50,51,52,53) and (i in V['center'] or j in V['center']):r='center'
 else:r=None
 if r is None:openA.append([i,c,w])
 else:M[i,c]=r;N[r]+=1
print('1220 pair cells:',dict(N),'remaining',len(openA),'weighted',sum(r[-1] for r in openA))
R.joinpath('pair_coverage_m0.json').write_text(json.dumps({'pair_cells':len(Z),'pair_census_weight':sum(Z.values()),'dispositions':[[i,c,r] for (i,c),r in sorted(M.items())],'by_reason':dict(N),'unresolved':openA},indent=1)+'\n')
