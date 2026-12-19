"""Close the last local rank-nine cases by native cyclic symmetry."""
from pathlib import Path
from itertools import combinations
from fmm_ballard_standard_cyclic_two_fixed import seed
import json
load=lambda f:json.loads(Path(f).read_text())
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])
p=[]
for A,B,C in terms:
 pos=[j for j,T in enumerate(terms) if T==[C,A,B]]
 assert len(pos)==1;p.append(pos[0])
assert sorted(p)==list(range(23)) and all(p[p[p[i]]]==i for i in range(23))
sources=['C-FMM-323-Ballard-nine-uniform-audit.json','C-FMM-279-Ballard-nine-critical-rankone-audit.json',
         'C-FMM-336-Ballard-nine-lowrank-minor-powers-audit.json','C-FMM-337-Ballard-nine-unit-chain-audit.json',
         'C-FMM-350-Ballard-nine-enhanced-audit.json','C-FMM-360-Ballard-nine-global-quotient-audit.json']
W={}
for f in sources:
 x=load(f)
 if isinstance(x,dict):x=x.values()
 for r in x:
  if r.get('proved')=='forced_only':continue
  W.setdefault(tuple(r['ids']),[]).append(f)
S=load('C-FMM-362-Ballard-nine-verified-coverage.json')
N=load('C-FMM-255-Ballard-nine-Koszul-survivors.json')['survivors']
A={tuple(q['ids']) for q in N};assert len(A)==1398
assert set(W)<=A and len(W)==1389
D={tuple(r['ids']) for r in S['survivors']}
assert set(W)|D==A and set(W).isdisjoint(D)
out=[]
for ix,t0 in S['case_ids'].items():
 t=tuple(t0);n=tuple(sorted(p[i] for i in t));nn=tuple(sorted(p[i] for i in n))
 options=[(k,z) for k,z in [(1,n),(2,nn)] if z in W]
 if not options:
  print('unclosed',ix,t,n,nn,flush=True);continue
 out.append(dict(ids=t,case=int(ix),verified_rotations=[dict(power=k,ids=z,proof_files=W[z]) for k,z in options]))
assert {tuple(q['ids']) for q in out}<=D
R=dict(perm=p,koszul_candidates=len(A),directly_audited=len(W),cyclic_transfer=len(out),closed=len(W)+len(out),
       unclassified=len(D)-len(out),all_nine_subsets=817190,transfers=out)
from math import comb
assert comb(23,9)==R['all_nine_subsets']
Path('C-FMM-363-Ballard-nine-cyclic-transfer-audit.json').write_text(json.dumps(R,indent=2))
for q in out:print(q,flush=True)
print('coverage',R['all_nine_subsets'],R['closed'],R['unclassified'],flush=True)
