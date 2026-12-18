"""Certify rank >6 for singular concise 5×5×5 packets, or identify block splits."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations,product
import gzip,json,sys
from pathlib import Path
import numpy as np
from merge_weighted_pairs_exact import load,read
from rankone_slice_locus_packets import exact_rows
from koszul_collision_packet_bounds import rank,local_tensor
HERE=Path(__file__).resolve().parent
P=10000019


def det(X):
    n=len(X);A=[list(map(F,r)) for r in X];v=F(1)
    for i in range(n):
        j=next((k for k in range(i,n) if A[k][i]),None)
        if j is None:return F(0)
        if j!=i:A[j],A[i]=A[i],A[j];v=-v
        q=A[i][i];v*=q
        for k in range(i+1,n):
            c=A[k][i]/q
            if c:
                for t in range(i+1,n):A[k][t]-=c*A[i][t]
    return v


def polynomial_product(L):
    f={(0,)*len(L[0]):F(1)}
    for a in L:
        g=defaultdict(F)
        for k,v in f.items():
            for i,c in enumerate(a):
                if c:g[k[:i]+(k[i]+1,)+k[i+1:]]+=v*c
        f=g
    return f


def count_nonzero_slice_det(A,axis):
    a,b,c=axis,(axis+1)%3,(axis+2)%3;n=len(A[a]);k=len(A[a][0]);S=defaultdict(F)
    for V in combinations(range(k),n):
        q=det([[r[i] for i in V] for r in A[b]])*det([[r[i] for i in V] for r in A[c]])
        if not q:continue
        L=[tuple(A[a][j][i] for j in range(n)) for i in V]
        for I,x in polynomial_product(L).items():S[I]+=q*x
    return sum(bool(q) for q in S.values())


def centroid(T):
    n=T.shape[0];assert T.shape==(n,n,n);A=np.zeros((2*n**3,3*n*n),dtype=np.int64)
    for r,(i,j,k) in enumerate(product(range(n),repeat=3)):
        A[2*r:2*r+2,i*n:(i+1)*n]=T[:,j,k]
        A[2*r,n*n+j*n:n*n+(j+1)*n]=-T[i,:,k]
        A[2*r+1,2*n*n+k*n:2*n*n+(k+1)*n]=-T[i,j,:]
    return 3*n*n-rank(A%P)


def run(p):
    X=json.load(open(HERE/(Path(p).name.removesuffix('.txt.gz')+'-koszul-packet-rank-obstructions.json')))
    B=[q for q in X if len(q['ids'])==7 and q['span_dims']==[5,5,5] and q['koszul_lower']==6]
    ids={i for b in B for i in b['ids']};F0={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in ids:F0[i]=read(L)
    O=[];counts=Counter()
    for q in B:
        T=[F0[i] for i in q['ids']];A=[]
        for k in range(3):
            N=[dict(V[k]) for w,V in T];J=sorted({x for u in N for x in u});R=[[v.get(i,0)*(w if k==0 else 1) for (w,_),v in zip(T,N,strict=True)] for i in J]
            L,_=exact_rows(R);assert len(L)==5;A.append(L)
        ds=[count_nonzero_slice_det(A,a) for a in range(3)];c=centroid(local_tensor(T));b=not any(ds) and c<3
        o=dict(ids=q['ids'],determinant_nonzero_monomials=ds,centroid_dimension_upper=c,lower_rank_7=b);O.append(o);counts[(tuple(ds),c,b)]+=1
    for k,v in counts.items():print(k,v,flush=True)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-singular-slice-centroid.json')).write_text(json.dumps(O,indent=2))

if __name__=='__main__':run(sys.argv[1])
