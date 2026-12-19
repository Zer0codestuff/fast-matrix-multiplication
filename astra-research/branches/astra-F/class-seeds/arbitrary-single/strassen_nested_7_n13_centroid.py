#!/usr/bin/env python3
"""Find algebraic direct-sum projections in the five small nested r13 residual types."""
from local_koszul_bounds import *
from strassen_nested_7_n12_alternating import annihilator

def dims(u,R):
    h=0;D=[];Q=[]
    for d in R:
        row=tuple((u>>(h+i*d))&((1<<d)-1) for i in range(d));h+=d*d
        D.append(len(system_cols(row)));Q.append(row)
    return D,Q
def act(Q,R):
    r=[]
    for d,A in zip(R,Q):
        r.append(tuple(xor_words(A[j] for j in bits(A[i])) for i in range(d)))
    return tuple(r)
def dense(T,R):
    D=[0]*math.prod(R)
    for t in T:
        for i,j,k in product(*map(bits,t)):D[(i*R[1]+j)*R[2]+k]^=1
    return D
def centroid(d):
    R=d['rank_type'];T=d['terms'];D=dense(T,R)
    I=list(product(*(range(x) for x in R)))
    F={x:j for j,x in enumerate(I)}
    sh=(0,R[0]**2,R[0]**2+R[1]**2);n=sum(x*x for x in R);M=[]
    for xt in I:
        rows=[0,0,0]
        for m in range(3):
            u,v=xt[m],list(xt)
            for j in range(R[m]):
                v[m]=j
                if D[F[tuple(v)]]:rows[m]|=1<<(sh[m]+u*R[m]+j)
        M.extend((rows[0]^rows[1],rows[0]^rows[2]))
    B=annihilator(M,n);idempotents=[]
    if len(B)>20:return len(B),None
    S=[0]
    for b in B:S.extend([b^r for r in S])
    for u in S:
        J,M0=dims(u,R)
        if not any(J) or J==R:continue
        if act(M0,R)!=tuple(M0):continue
        idempotents.append((u,J,M0))
    return len(B),idempotents
if __name__=='__main__':
    F=json.loads((H/'pair49_deep_removals_classified_n13_nested7.json').read_text())
    out=[]
    for i,d in enumerate(F):
        if max(d['rank_type'])>=9:continue
        b,a=centroid(d);out.append((i,b,a))
        print(i,d['rank_type'],b,len(a or []),[x[1] for x in a or []],flush=True)
    (H/'strassen_nested_7_n13_centroid.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
