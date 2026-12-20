#!/usr/bin/env python3
import json,sys
from pathlib import Path
from collections import Counter
P='strassen_nested_quota4_nine_triangle_network_' 
def parse(p):
 A={}
 for i,a,b,c,k,*L in (list(map(int,l.split())) for l in open(P+p+'_m0.txt')):
  t=(i,a,b,c,k);assert t not in A and len(L)==len(set(L));A[t]=set(L)
 return A
p=sys.argv[1] if len(sys.argv)>1 else 'tiles'
old=sys.argv[2] if len(sys.argv)>2 else 'maps'
A=parse(old);B=parse(p);A={t:q for t,q in A.items() if q}
assert A.keys()==B.keys()
assert all(B[k]<=v for k,v in A.items())
M=Counter();N=Counter();F=Counter();G=Counter()
for (i,a,b,c,k),q in A.items():M[i,k]+=len(q)
for (i,a,b,c,k),q in B.items():
 N[i,k]+=len(q);F[k]+=len(q);G[k]+=bool(q)
L={(i,c):w for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_preF148.json'))['cells']}
Z={k for k in L if not N[k]}
print('maps before',sum(M.values()),'after',sum(N.values()),'per code',dict(sorted(F.items())),'gauges',dict(sorted(G.items())))
print('excluded cumulative',len(Z),sum(L[k] for k in Z),sorted(Z),'remaining',len(L)-len(Z),sum(L[k] for k in L.keys()-Z))
Path(P+p+'_closed_m0.json').write_text(json.dumps(sorted(Z),separators=(',',':'))+'\n')
