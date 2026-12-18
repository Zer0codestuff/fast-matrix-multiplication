"""One exact F3 clean atom modulo the full simple-tangent envelope."""
from itertools import product,combinations
import numpy as np
from packet_18_two_high_inside_carry import D,P,rank,tp,lift,quotient_map,mat,subsolve,red,echelon,relaxed_clean
from packet_18_two_high_inside_helper_screen import quick,full_exterior

def solve(C,T,q=None):
    if q is None:q=quick(C,T)
    R=P.basis(mat([v for t in T for v in P.tan(t)]))
    H=red(C.ravel(),R).reshape(C.shape)
    if not H.any():return dict(possible=True,clean=None)
    nz=[k for k in range(3) if q[k]==1]
    if not nz:
        v=relaxed_clean(H,R,C)
        return dict(possible=bool(v.get('one_clean_possible_pairs')),exhaustive=v)
    best=None
    for k in nz:
        info,D=full_exterior(C,T,k,1)
        if not info['rank']:return dict(possible=False,reason='no pair rank-one lift',**info)
        count=sum(len(v) for v in D.values())
        if best is None or count<best[0]:best=(count,k,D)
    count,k,D=best
    q,p=sorted(((k+1)%3,(k+2)%3))
    sh=C.shape
    B=np.eye(sh[k],dtype=np.int64)
    for G in D.values():
        for z in G:
            M=z.reshape(sh[q],sh[p]);w=np.flatnonzero(M.ravel())[0]
            i,j=divmod(int(w),sh[p]);x,y=M[:,j],M[i,:]*M[i,j]%3
            assert np.array_equal(np.outer(x,y)%3,M)
            t=[None]*3;t[q]=x;t[p]=y
            A=[]
            for b in B:
                t[k]=b;A.append(red(tp(*t).ravel(),R))
            if any(red(H.ravel(),P.basis(A))):continue
            # Reconstruct a witnessing third factor even if A is not independent.
            js=[]
            for j,a in enumerate(A):
                if rank([*[A[i] for i in js],a])>len(js):js.append(j)
            t[k]=np.zeros(sh[k],dtype=np.int64)
            t[k][js]=subsolve(H.ravel(),[A[j] for j in js])
            assert not red((C-tp(*t)).ravel(),R).any()
            return dict(possible=True,clean=[list(map(int,v)) for v in t],tested_pair_lifts=count,axis=k)
    return dict(possible=False,tested_pair_lifts=count,axis=k)
