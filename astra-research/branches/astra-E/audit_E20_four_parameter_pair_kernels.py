"""Reduce every possible pair kernel on the exact mixed family to a small pencil."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
import gzip,json
from flint import fmpq,fmpq_mat
from merge_weighted_pairs_exact import load,read
from obstruction_collision_packet_ranks import basis,P
from rankone_slice_locus_packets import kernel
HERE=Path(__file__).resolve().parent

def mat(A):return fmpq_mat([[fmpq(x.numerator,x.denominator) if isinstance(x,F) else fmpq(x) for x in q] for q in A])
def enum(Q):return {j:v for j,v in enumerate(Q) if v}
def ev(q):a=F(q);return a.numerator*pow(a.denominator,-1,P)%P

def outer(A,B,stride):return {i*stride+j:x*y for (i,x),(j,y) in product(A.items(),B.items()) if x and y}
def matrix(X):
    J=defaultdict(dict)
    for k,D in enumerate(X):
        for i,v in D.items():J[i][k]=v
    return J
def colbasis(V):
    J=matrix(V);M=[[ev(q.get(i,0)) for i in range(len(V))] for q in J.values()]
    I=basis(M);Z=list(J)
    return basis(list(zip(*(M[i] for i in I)))),[Z[i] for i in I]

def audit(A,D,j,shape):
    k,h=(j+1)%3,(j+2)%3;side=shape[h]*shape[j];cols=[outer(V[k],V[h],side) for V in A];E=defaultdict(list);stored=[]
    for p,X in enumerate(D):
        for i,r,R in X:
            i=int(i)
            if r==j:continue
            u,v=A[i][k],A[i][h]
            if r==k:u=R
            else:v=R
            V=outer(u,v,side);E[i].append((p,len(stored)));stored.append(V)
    T,Z=colbasis(stored);W=[stored[i] for i in T];rankW=len(T);s0=len(A)
    assert rankW and len(Z)==len(T)
    H=mat([[q.get(i,0) for q in W] for i in Z]).inv()
    X=H*mat([[q.get(i,0) for q in stored] for i in Z]);C=[{i:F(int(X[i,j0].numerator),int(X[i,j0].denominator)) for i in range(X.nrows()) if X[i,j0]} for j0 in range(len(stored))]
    J=matrix(W)
    assert all(v.get(i,0)==sum(w*C[k].get(j0,0) for j0,w in J.get(i,{}).items()) for k,v in enumerate(stored) for i in set(v)|set(J))
    T,I=colbasis(cols+W);J=matrix(cols+W);V=[[J[i].get(k,0) for k in range(s0+rankW)] for i in I];ker=kernel(V,s0+rankW)
    assert all(not sum(v[k]*u for k,u in row.items()) for v in ker for row in J.values())
    assert len(ker)==s0+rankW-len(T)
    O=[]
    for i in range(rankW):
        Y=[]
        for u in ker:
            X=[-u[s0+i]]+[F(0)]*len(D)
            for k,qq in E.items():
                for p,l in qq:X[p+1]+=u[k]*C[l].get(i,0)
            Y.append(list(map(str,X)))
        O.append(Y)
    return dict(mode=j,term_columns=s0,combined_column_rank=len(T),variation_rank=rankW,intersection_dim=len(ker),constant_linear_pencil=O,kernel_coefficients=[[str(u) for u in v[:s0]] for v in ker])

def run(swap):
    t0=perf_counter();s=json.load(open(HERE/('d27-E20-two-anchor-edge-swap-closed-family.json' if swap else 'd27-E20-two-anchor-edge-exact-family.json')));I=s['ids'];Y={i:k for k,i in enumerate(I)};G={}
    with gzip.open(HERE/s['source'],'rt') as f:
        shape,n=load(f)
        for i,L0 in enumerate(f):
            if i in Y:G[Y[i]]=[dict(V) for V in read(L0)[1]]
    A=[G[k] for k in range(len(I))]
    D=[[(Y[i],j,{k:F(v) for k,v in H}) for i,j,H in P] for P in s['directions']];out=[]
    for j in range(3):
        q=audit(A,D,j,shape);out.append(q)
        print({k:v for k,v in q.items() if not isinstance(v,list)},'seconds',round(perf_counter()-t0,1),flush=True)
    (HERE/('d27-E20-eight-parameter-edge-family-pair-kernel-pencil.json' if swap else 'd27-E20-four-parameter-edge-family-pair-kernel-pencil.json')).write_text(json.dumps(out,indent=2))
if __name__=='__main__':run(len(__import__('sys').argv)>1)
