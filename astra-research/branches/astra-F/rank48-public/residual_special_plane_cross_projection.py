#!/usr/bin/env python3
"""Pair vanishing of the three intrinsic 2-planes; supports a cross-mode rank15 cut."""
from residual_nilpotent_pencil_windows import D
from residual_structure import rank
from itertools import product
import json,sys
def main(name):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text())['residual']
    J=json.loads((D/(name+'_residual_nilpotent_pencil_windows.json')).read_text())
    P=[list(map(int,q))[:2] for q in J]
    support=[(a,b,c) for a,b,c in product(range(8),repeat=3) if R[64*a+8*b+c]%2]
    all_reports=[]
    for K in ((0,),(1,),(2,),(0,1),(0,2),(1,2),(0,1,2)):
        dims=[2 if x in K else 8 for x in range(3)]
        M=[]
        for q in product(*(range(d) for d in dims)):
            u=sum(all((P[m][i]>>z&1 if m in K else i==z) for m,(i,z) in enumerate(zip(q,w))) for w in support)%2
            M.append(u)
        r=[]
        for m in range(3):
            Ks={}
            for k,v in zip(product(*(range(d) for d in dims)),M):
                if v:
                    rem=tuple(x for i,x in enumerate(k) if i!=m)
                    Ks[rem]=Ks.get(rem,0)|(1<<k[m])
            r.append(rank(list(Ks.values())))
        if len(K)>1:assert not any(M)
        else:assert r==[2 if m in K else 6 for m in range(3)]
        all_reports.append({'mode_projections':K,'dims':dims,'support':sum(M),'flattening_ranks':r})
    (D/(name+'_special_plane_cross_projections.json')).write_text(json.dumps({'plane_bases':P,'tests':all_reports},separators=(',',':'))+'\n')
    print(name,P,all_reports,flush=True)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
