"""Use small flattenings/Strassen commutators to filter collision packets."""
from collections import Counter
from itertools import permutations,product,combinations
from pathlib import Path
from random import Random
from time import perf_counter
import gzip,json,sys
import numpy as np
from merge_weighted_pairs_exact import load,read
HERE=Path(__file__).resolve().parent
P=10000019


def basis(A):
    B={};out=[]
    for i,r in enumerate(A):
        u=list(map(int,r))
        for k,b in sorted(B.items()):
            c=u[k]
            if c:u=[(x-c*y)%P for x,y in zip(u,b)]
        p=next((k for k,x in enumerate(u) if x),None)
        if p is None:continue
        c=pow(u[p],-1,P);B[p]=[(v*c)%P for v in u];out.append(i)
    return out


def inv(A):
    n=len(A);W=np.column_stack((A,np.eye(n,dtype='int64')))%P
    for k in range(n):
        c=np.flatnonzero(W[k:,k]);
        if not len(c):return None
        i=k+int(c[0]);W[[i,k]]=W[[k,i]];W[k]=W[k]*pow(int(W[k,k]),-1,P)%P
        v=W[:,k].copy();v[k]=0;W=(W-v[:,None]*W[k])%P
    return W[:,n:]


def fixed_basis(q,j):
    rows=sorted({i for w,V in q for i,x in V[j]});D=[dict(V[j]) for w,V in q];E=[[d.get(r,0)%P for d in D] for r in rows]
    I=basis(E);return np.array([E[i] for i in I],dtype=np.int64),[rows[i] for i in I]


def witness(q):
    B=[fixed_basis(q,i) for i in range(3)];A=[a for a,_ in B];dim=tuple(map(len,A));W=np.array([w.numerator*pow(w.denominator,-1,P)%P for w,_ in q]);T=np.zeros(dim,dtype=np.int64)
    for k in range(len(q)):
        H=np.multiply.outer(A[0][:,k],A[1][:,k])%P;T=(T+np.multiply.outer(H,A[2][:,k])%P*W[k])%P
    l=max(len(basis(T.transpose(a,b,c).reshape(dim[a],-1))) for a,b,c in ((0,1,2),(1,2,0),(2,0,1)))
    result=dict(span_dims=dim,lower=l,witness=None)
    for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
        k=min(dim[b],dim[c]);
        if k<2:continue
        M=T.transpose(a,b,c)[:,:k,:k];h=len(M);d=None;coeff=None
        rng=Random(2215+a+len(q))
        for u in [np.eye(h,dtype=np.int64)[i] for i in range(h)]+[np.array([rng.randrange(8) for i in range(h)],dtype=np.int64) for t in range(16)]:
            d=inv(np.sum(M*u[:,None,None],axis=0)%P)
            if d is not None:coeff=u;break
        if d is None:continue
        C=M@d%P;pairs=[(M[c0],M[c1]) for c0,c1 in combinations(range(h),2)];D=[(C[c0],C[c1]) for c0,c1 in combinations(range(h),2)]
        for r,(x,y) in enumerate(D):
            R=(x@y-y@x)%P;z=len(basis(R));t=k+(z+1)//2
            if t>result['lower']:
                result['lower']=t;result['witness']=dict(slice_axis=a,size=k,combination=list(map(int,coeff)),commutator_rank=z,basis_pair=r)
                if t>=len(q):return result
    return result


def run(p):
    X=json.load(open(HERE/(Path(p).name.removesuffix('.txt.gz')+'-collision-packets.json')));B=[tuple(x['ids']) for x in X['eligible_components']];B+=list(map(tuple,X['connected_four_colour_packets']));ids={j for h in B for j in h};F={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in ids:F[i]=read(L)
    t0=perf_counter();ret=[];S=Counter()
    for h in dict.fromkeys(B):
        a=witness([F[i] for i in h]);a['ids']=h;S[(len(h),a['span_dims'],a['lower'])]+=1
        if a['lower']<len(h):ret.append(a)
    print('packets',len(dict.fromkeys(B)),'seconds',round(perf_counter()-t0,1),flush=True)
    for (q,d,l),c in sorted(S.items()):print(q,d,l,c,flush=True)
    data=dict(source=p,profiles={str(k):v for k,v in sorted(S.items())},not_eliminated=ret)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-packet-rank-obstructions.json')).write_text(json.dumps(data,indent=2))

if __name__=='__main__':run(sys.argv[1])
