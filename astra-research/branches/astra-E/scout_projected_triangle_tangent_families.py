"""Finite exact tangent audit after edge omission, with and without one orientation."""
from fractions import Fraction as F
from itertools import permutations,product
from pathlib import Path
import json
from verify_abstract_triangle_packet_ranks import abstract
from scout_edge_plus_anchored_triangles import tangent
HERE=Path(__file__).resolve().parent

def run():
    T0=abstract(3);X=list(product(range(4),permutations(range(3),2)));Y=[tuple(sorted(e)) for b,e in X];Q=tuple(sorted(set(Y)))
    V0={e for e in ((0,1),(1,2),(2,0))};out=[]
    for o in (None,0,1):
        T=[]
        for w,V in T0:
            A=[tuple((i,c) for i,c in U if Y[i]!=Q[j] and (o is None or int(X[i][1] not in V0)==o)) for j,U in enumerate(V)]
            if all(A):T.append((w,A))
        B,_=tangent(T,scaled=True)
        print('orientation',o,'terms',len(T),'span',B['shape'],'nullity',B['nullity_upper'],'known',B['elementary_span'],'extra',B['excess'],flush=True)
        out.append(dict(orientation=o,terms=len(T),data=B))
    (HERE/'abstract-triangle-projected-tangent-families.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
