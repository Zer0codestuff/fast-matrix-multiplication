"""Exact 5D tensor-isometry comparison for surviving four-Boolean-atom profiles."""
from itertools import product
from functools import reduce,lru_cache
from operator import xor
from pathlib import Path
from collections import Counter
import argparse,json
from fmm_binary_cyclic_diagonal_template import bits,rankrows
from fmm_binary_cyclic_five_regular_models import BIL,basis
from fmm_binary_cyclic_residual_cubes import transpose,pack,cyc
from fmm_binary_cyclic_five_mixed_transverse import contr

def dot(a,b):return (a&b).bit_count()%2

@lru_cache(None)
def onbases(G):
    def B(a,b):return dot(reduce(xor,(G[i] for i in bits(a)),0),b)
    vals=[a for a in range(1,1<<len(G)) if B(a,a)]
    def walk(P,H):
        if len(P)==len(G):yield tuple(P);return
        for a in H:yield from walk(P+[a],[b for b in H if not B(a,b)])
    return tuple(walk([],vals))

def transform(t,frm,dm):
    chunks=[contr(t,x) if dm==9 else reduce(xor,((t>>(dm*dm*i))&((1<<(dm*dm))-1) for i in bits(x)),0) for x in frm]
    G=[[[(dm*j+i) for j in bits(x)] for i in range(dm)] for x in frm]
    o=0
    for i,c in enumerate(chunks):
        for j,u in enumerate(frm):
            a=reduce(xor,((c>>(dm*k))&((1<<dm)-1) for k in bits(u)),0)
            for k,v in enumerate(frm):o|=dot(a,v)<<(25*i+5*j+k)
    return o

P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
J=json.loads(Path('C-FMM-128-F2-six-cube-Gorenstein-Boolean-ideals.json').read_text())
D=json.loads(Path('C-FMM-127-F2-six-gorenstein-models.json').read_text())
T0=sum(1<<(81*(3*i+j)+9*(3*j+k)+(3*k+i)) for i,j,k in product(range(3),repeat=3))
C=Counter();seen={}
for k,q in enumerate(J['survivors']):
    R0=[(x,z,y) if s else (x,y,z) for (x,y,z),s in zip(q['bases'],q['orientation'])]
    T=T0^reduce(xor,(cyc(*u) for u in R0),0)^reduce(xor,(pack(e,e,e) for e in q['atoms']),0)
    L=basis([x for x in range(1,512) if not any(BIL(x,e) for e in q['atoms'])])
    assert len(L)==5
    G=tuple(sum(BIL(u,v)<<j for j,v in enumerate(L)) for u in L)
    O=onbases(G);assert len(O)==720
    F=[reduce(xor,(L[j] for j in bits(w)),0) for w in range(1,32)]
    for v in O:
        frm=[transpose(F[i-1]) for i in v]
        s=transform(T,frm,9)
        seen.setdefault(s,set()).add(k)
    C['oriented_candidates']+=1
C['normalized_target_forms']=len(seen)
out=[]
for k,q in enumerate(D['models']):
    assert q['d']==5 and q['rank']==5
    O=onbases(tuple(q['B']));assert len(O)==720
    s=transform(q['T'],O[0],5)
    C['model_comparisons']+=1
    if s in seen:out.append(dict(model=k,targets=sorted(seen[s]),tensor_hex=hex(s)))
J=dict(counts=dict(C),matches=out)
Path(a.out).write_text(json.dumps(J,separators=(',',':')))
print(json.dumps(dict(C),indent=2));print('matches',len(out))
