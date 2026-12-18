"""Simultaneous B/C-exterior carry screen after fixing the one clean pair space."""
from collections import Counter
from itertools import product
from pathlib import Path
import numpy as np
import json
from packet_18_common_secant import A,P,mat,echelon

def chart(r):
    i=r['extension'];k,L=list(A.D.GG.items())[i]
    F=[*A.D.L0.values(),*L]
    R=A.D.test(i,k,F,include_rows=True)
    ids=r['old_helpers'];_,H=A.updated(ids)
    da,db,dc=P.ds
    aa,bb,cc=H.shape
    F0=H[da:];E0=R['envelope_rows'][0]
    def exp(v):
        x=np.zeros((bb,cc),dtype=np.int64);x[:db,:dc]=mat(v).reshape(db,dc);return x
    EM=P.basis([exp(x).ravel() for x in E0.values()])
    S=mat(echelon([P.quotient(f.ravel(),EM) for f in F0]))
    Q=mat(r['secant'][0]['surviving'][0]['key'])
    G=np.concatenate([S,[Q]])
    points=tuple((a,b,c) for a,b,c in product(range(da),range(bb),range(cc)) if b>=db or c>=dc)
    dim=len(points)
    clean=[tuple(f[b*cc+c] if a==i else 0 for a,b,c in points) for i in range(da) for f in G]
    span_B=[tuple(f[a*dc+c] if b==j and c<dc else 0 for a,b,c in points)
            for j in range(db,bb) for f in R['envelope_rows'][1].values()]
    span_C=[tuple(f[a*db+b] if c==j and b<db else 0 for a,b,c in points)
            for j in range(dc,cc) for f in R['envelope_rows'][2].values()]
    p=P.basis(clean+span_B+span_C)
    target=tuple(H[a,b,c] for a,b,c in points)
    remain=P.quotient(target,p)
    return dict(extension=i,dims=H.shape,coarse_checked_coordinates=dim,matrix_rank=len(p),possible=not any(remain),
        residual_support=sum(bool(a) for a in remain))

if __name__=='__main__':
    Q=json.load(open('packet_18_common_secant_full_result.json'))['rows']
    O=[]
    for r in Q:
        s=chart(r);O.append(s);print(s,flush=True)
    Path('packet_18_coupled_outer_screen_result.json').write_text(json.dumps(O,indent=2)+'\n')
