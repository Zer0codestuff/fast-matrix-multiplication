#!/usr/bin/env python3
"""Census of exact local templates relative to the newly discovered kernel projections."""
from pathlib import Path
from collections import Counter
import json
from fractions import Fraction as Q
from fmm_a2203_kernel_dissection_no_double_replay import f

def Aproj(a):return a[4],a[6]-a[7],a[8],a[11]
def Cproj(c):return c[0],c[1],c[2],c[3],c[11]
def main():
 J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
 A=[tuple(tuple(map(int,v))for v in t)for t in J['terms']]
 T=f(A);K=[('A2150',A)]
 path=[Path('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json')]+list(Path('.').glob('FMM-A2160-core17-param*exact.json'))+list(Path('.').glob('FMM-A2177-*r17-exact-*.json'))
 for q in sorted(path):
    z=json.load(q.open())
    if not all(h in z for h in 'uvw'):continue
    V=list(zip(*[[tuple(map(Q,r))for r in z[h]]for h in 'uvw']))
    if f(V)!=T:continue
    K.append((q.name,V))
 O=[];C=Counter()
 for name,L in K:
    hR=[i for i,(u,v,w) in enumerate(L)if any(Cproj(w))]
    hL=[i for i,(u,v,w) in enumerate(L)if any(Aproj(u))]
    X=sorted(set(hR)&set(hL));C[len(X)]+=1
    O.append(dict(name=name,hR=len(hR),hL=len(hL),double=X))
 print('verified',len(K),'histogram',dict(C),'leaders',sorted(O,key=lambda z:-len(z['double']))[:8],flush=True)
 Path('FMM-A2211-existing-core17-double-contact-census.json').write_text(json.dumps(dict(hist=C,tapes=O),indent=2)+'\n')
if __name__=='__main__':main()
