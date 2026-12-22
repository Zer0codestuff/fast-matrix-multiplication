from pathlib import Path
from itertools import product
import json, hashlib
P=Path(__file__).parent
D=P.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=D.read_bytes();sha=hashlib.sha256(raw).hexdigest()
assert sha=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
Z=json.loads(raw)['slot_factors']
# Exponent order t0,t0-1,t1,t1-1,t2,t2-1. Indices zero based.
patterns=[
 ((-1,0,0,0,0,0),1,((3,3,22),(22,29,29),(29,22,3))),
 ((1,0,0,0,0,0),1,((4,4,12),(12,26,26),(26,12,4))),
 ((0,-1,0,0,0,0),1,((0,0,27),(27,44,44),(44,27,0))),
 ((0,1,0,0,0,0),-1,((0,19,19),(19,0,40),(40,40,0))),
 ((0,0,-1,0,0,0),1,((0,28,0),(28,36,36),(36,0,28))),
 ((0,0,1,0,0,0),1,((2,22,2),(22,37,37),(37,2,22))),
 ((0,0,0,0,-1,0),1,((0,0,17),(17,30,0),(30,17,30))),
 ((0,0,0,0,1,0),1,((1,1,21),(21,27,1),(27,21,27))),
 ((0,0,0,0,0,-1),1,((0,0,14),(14,41,0),(41,14,41))),
 ((0,0,0,0,0,1),-1,((1,14,1),(14,1,42),(42,42,14)))
]
def prod(a):
 q=1
 for z in a:q*=z
 return q
R=[]
def desc(W):
    L=[]
    for a,h in enumerate(W):
        G=Z[h][a];e=G[0][0]
        assert all(t==e for t,v in G)
        degree=[max(u[j]for t,v in G for u,c in v)for j in range(3)]
        b=max(sum(abs(c)for u,c in v)for t,v in G)
        L.append((G,e,degree,b))
    return L
def ev(W,t):
    matrices=[[sum(c*prod(z**h for z,h in zip(t,u))for u,c in b)for _,b in L]for L,e,g,n in W]
    A,B,C=matrices
    return sum(A[4*i+j]*B[4*j+k]*C[4*k+i]for i,j,k in product(range(4),repeat=3))
for powers,sign,motif in patterns:
    # Each term label appears with the same multiplicity in EACH leg, so all
    # scalar rescalings cancel, not just independent common ring factors.
    assert sorted(a for a,_,_ in motif)==sorted(b for _,b,_ in motif)==sorted(c for _,_,c in motif)
    B=[desc(W)for W in motif]
    e=[sum(e[j]for W in B for _,e,g,n in W)for j in range(6)]
    deg=[sum(g[j]for W in B for _,e,g,n in W)for j in range(3)]
    pos=tuple(max(x,0)for x in powers);neg=tuple(max(-x,0)for x in powers)
    d=[max(deg[j]+neg[2*j]+neg[2*j+1],sum(e[2*j:2*j+2])+pos[2*j]+pos[2*j+1])for j in range(3)]
    C=64**3*prod(n for W in B for _,e,g,n in W)*2**sum(neg[1::2])+2**(sum(e[1::2])+sum(pos[1::2]))
    base=C+2;t=[base,base**(d[0]+1),base**((d[0]+1)*(d[1]+1))]
    z=[x for q in t for x in (q,q-1)]
    U=prod(ev(W,t) for W in B)*prod(x**y for x,y in zip(z,neg))
    V=sign*prod(x**(a+b) for x,a,b in zip(z,e,pos))
    # If nonzero difference had this evaluated value 0, its leading lowest base
    # digit (an individual mixed monomial coefficient) would be a nonzero multiple
    # of base despite its strict coefficient bound. Thus all coefficients vanish.
    assert U==V,(powers,motif)
    R.append({'exponents':powers,'sign':sign,'motif':motif,'pack':base,'individual_degrees':d})
O={'status':'PASS','d1069_source_sha':sha,'verified_exact_balanced_unit_invariants':R}
print(json.dumps(O,indent=2))
(P/'verified_scalar_integrality_obstruction.json').write_text(json.dumps(O,indent=2)+'\n')

