"""Enumerate exact rank-one matrices in the narrowed clean pair classes of the five-helper case."""
from collections import defaultdict, Counter
from itertools import product,combinations
from pathlib import Path
import numpy as np
import json
from packet_18_common_secant import A, P, mat, reduce_visible, projective, echelon

def completions(M,E,b,c):
    n,m=M.shape
    suffix=np.argwhere(M[b:,:])
    if not len(suffix) and np.any(M[:,c:]):
        for z,V in completions(M.T,P.basis([mat(u).reshape(n,m).T.ravel() for u in E.values()]),c,b):yield V,z
        return
    Mq=tuple(M.ravel())
    if not len(suffix):
        assert not np.any(M[:,c:])
        # Up to sign, rank-one factors normalized before matching.
        H=[mat(t) for t in projective(b)];R=[mat(t) for t in projective(c)]
        for u,v in product(H,R):
            w=np.zeros(n,dtype=np.int64);w[:b]=u
            z=np.zeros(m,dtype=np.int64);z[:c]=v
            for s in (1,2):
                U=w*s%3
                if not any(P.quotient((np.outer(U,z).ravel()-M.ravel())%3,E)):
                    yield U,z
        return
    i,j=map(int,suffix[0]);i+=b
    V=M[i].copy()
    ss=np.flatnonzero(V[c:])
    if len(ss):
        k=c+int(ss[0]);L=M[:,k]*int(V[k])%3
        W=np.outer(L,V)%3
        if not any(P.quotient((W.ravel()-M.ravel())%3,E)):
            yield L,V
        return
    t=M[b:,j]*int(M[i,j])%3
    for v in product(range(3),repeat=b):
        L=mat([*v,*t])
        W=np.outer(L,V)%3
        if not any(P.quotient((W.ravel()-M.ravel())%3,E)):yield L,V

def collect(r0):
    i=r0['extension'];k,L=list(A.D.GG.items())[i]
    R=A.D.test(i,k,[*A.D.L0.values(),*L],include_rows=True)
    ids=r0['old_helpers'];_,H=A.updated(ids)
    F0=H[A.P.ds[0]:]
    n,m=F0.shape[1:];b,c=A.P.ds[1],A.P.ds[2]
    def exp(v):
        x=np.zeros((n,m),dtype=np.int64);x[:b,:c]=np.asarray(v).reshape(b,c);return x
    E=[exp(x) for x in R['envelope_rows'][0].values()]
    EM=P.basis([x.ravel() for x in E])
    D=echelon([P.quotient(f.ravel(),EM) for f in F0])
    S=r0['secant'][0]['surviving'][0]
    V=mat([*D,S['key']])
    out=[]
    for q in S['coefficients']:
        M=mat(q)@V%3
        MM=M.reshape(n,m)
        j=bool(np.any(MM[b:]))+2*bool(np.any(MM[:,c:]))
        L=list(completions(MM,EM,b,c))
        assert L   # rank-one class certificate
        for u,v in L:assert not any(P.quotient((np.outer(u,v).ravel()-M)%3,EM))
        out.append(dict(q=q,visible=j,count=len(L),pairs=[[u.tolist(),v.tolist()] for u,v in L]))
    return out

if __name__=='__main__':
    data=json.load(open('packet_18_common_secant_full_result.json'))['rows']
    O=[]
    for r in data:
        L=collect(r)
        row=dict(extension=r['extension'],ids=r['old_helpers'],rankone_terms=L)
        O.append(row)
        print(row['extension'],[(t['visible'],t['count']) for t in L],flush=True)
        Path('packet_18_clean_pairs_result.json').write_text(json.dumps(O,indent=2)+'\n')
