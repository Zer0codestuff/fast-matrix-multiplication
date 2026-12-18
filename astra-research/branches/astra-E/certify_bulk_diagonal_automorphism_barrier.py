"""Rigidity of the diagonal completion under arbitrary edge-block colour automorphisms."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,permutations
from pathlib import Path
from sympy import symbols,Poly,QQ
import json
from verify_abstract_triangle_packet_ranks import abstract
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent

def run():
    T=abstract(3);X=list(product(range(4),permutations(range(3),2)))
    CW=defaultdict(F)
    for w,V in T:
        for (i,u),(j,v),(l,t) in product(*V):CW[i,j,l]+=w*u*v*t
    CW={p:v for p,v in CW.items() if v}
    E=tuple(sorted(set(tuple(sorted(e)) for b,e in X)));Eid=[E.index(tuple(sorted(e))) for b,e in X]
    O={e:0 for e in ((0,1),(1,2),(2,0))};O.update({e:1 for e in ((1,0),(2,1),(0,2))})
    supports={}
    for p in permutations(range(3)):
        R=[q for q in CW if tuple(Eid[i] for i in q)==p]
        pairs={tuple(O[X[i][1]] for i in q) for q in R};assert len(pairs)==1
        o=next(iter(pairs));assert len(set(o))==1
        # The nonzero all-different block is exactly one orientation and is
        # concise in its four-dimensional colour supports (disjoint slices).
        counts=[]
        for j in range(3):
            W=[[CW.get(tuple(x[:j])+(k,)+tuple(x[j:]),0) for x in product(*[[i for i in range(len(X)) if Eid[i]==p[t] and O[X[i][1]]==o[j]] for t in range(3) if t!=j])] for k in range(len(X)) if Eid[k]==p[j] and O[X[k][1]]==o[j]]
            r=len(exact_rows(W)[0]);assert r==4;counts.append(r)
        supports[p]=(o[0],counts)
    Q=json.load(open(HERE/'abstract-triangle-offdiag-color-determinants.json'));P0=defaultdict(set);v=symbols('a:4')
    for s in Q:
        p,j=s['edge_pattern'],s['slice_mode'];h=p[j]
        if s['factors']:
            x=tuple(sorted((str(Poly(q,*v,domain=QQ).monic().as_expr()),a,b) for q,a,b in s['factors']));P0[j,h].add(x)
    X0=tuple(sorted((str(Poly(w,*v,domain=QQ).monic().as_expr()),2,1) for w in (v[0]+v[1],v[2]+v[3])))
    Y0=tuple(sorted((str(Poly(w,*v,domain=QQ).monic().as_expr()),2,1) for w in (v[0]+v[2],v[1]+v[3])))
    Z0=((str(Poly(v[0]*v[3]-v[1]*v[2],*v,domain=QQ).monic().as_expr()),2,2),)
    assert all({X0,Y0,Z0}<=a for a in P0.values()) and len(P0)==9,(P0,X0,Y0,Z0)
    # The edge-pattern magnitudes force all same-edge scalar exponents.
    # Work in the same forward ordered-edge convention as the symbolic
    # determinant scan; backwards is identical after directed relabeling.
    def row(p):return [int(k==p[j]) for j in range(3) for k in range(3)]
    A0={tuple(s['edge_pattern']) for s in Q if s['det']!='0'}
    # Full nonzero tensor block support, not just determinant blocks.
    eids=((0,1),(1,2),(2,0));V0={e:k for k,e in enumerate(eids)}
    R0={tuple(V0[X[i][1]] for i in p) for p in CW if all(X[i][1] in V0 for i in p)}-{(j,j,j) for j in range(3)}
    L=len(exact_rows([row(p) for p in sorted(R0)])[0]);S=[row((j,j,j)) for j in range(3)]
    assert len(exact_rows([row(p) for p in sorted(R0)]+S)[0])==L
    data=dict(ordered_edge_omission_supports={str(k):v for k,v in supports.items()},stabilizer_pencils=sorted((str(k),sorted(v)) for k,v in P0.items()),abs_scalar_rank=L, diagonal_scalar_rows_in_span=True)
    (HERE/'abstract-triangle-offdiag-arbitrary-GL-color-transfer.json').write_text(json.dumps(data,indent=2))
    print('all six distinct unordered edge blocks isolate one orientation and are concise; all 9 color roles have both hyperplane pairs + determinant quadric; scalar rank',L,'with all diagonal scalar rows in span',flush=True)
if __name__=='__main__':run()
