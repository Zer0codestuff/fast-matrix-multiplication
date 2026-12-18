"""Test Plücker constraints of a rank-(n+1) commuting dilation."""
from collections import Counter
from itertools import combinations,product
import gzip,json,sys
from pathlib import Path
import numpy as np
from merge_weighted_pairs_exact import load,read
from inspect_packet_commutator_geometry import inst
from koszul_collision_packet_bounds import local_tensor
from commuting_extension_scout import intersect,im
HERE=Path(__file__).resolve().parent
P=10000019


def pf(A):return (int(A[0,1])*int(A[2,3])-int(A[0,2])*int(A[1,3])+int(A[0,3])*int(A[1,2]))%P


def test(T,axis):
    Z,_=inst(T,axis)
    if Z is None:return None
    n=Z.shape[1];r=len(Z);assert r==4
    C={(i,j):(Z[i]@Z[j]-Z[j]@Z[i])%P for i,j in combinations(range(r),2)}
    Y=((1,0),(0,1),(1,1),(1,P-1));X=[]
    for i,j in product(range(n),repeat=2):
        A=np.zeros((r,r),dtype=np.int64)
        for (u,v),B in C.items():A[u,v]=B[i,j];A[v,u]=-B[i,j]%P
        a=pf(A)
        if a:return dict(axis=axis,obstruction='nondecomposable commutator coefficient',row=i,col=j,pfaffian=a)
        X.append(A)
    R=im(np.column_stack(list(C.values())));S=im(np.column_stack([A.T for A in C.values()]));
    if R.shape[1]!=2 or S.shape[1]!=2:return dict(axis=axis,ambient_images=[R.shape[1],S.shape[1]])
    i,j=next((i,j) for i,j in combinations(range(n),2) if (int(R[i,0])*int(R[j,1])-int(R[i,1])*int(R[j,0]))%P)
    u,v=next((i,j) for i,j in combinations(range(n),2) if (int(S[i,0])*int(S[j,1])-int(S[i,1])*int(S[j,0]))%P)
    A0=[[X[i*n+u],X[i*n+v]],[X[j*n+u],X[j*n+v]]]
    for a,b in product(Y,repeat=2):
        A=sum(a[k]*b[l]%P*A0[k][l] for k,l in product(range(2),repeat=2))%P
        v0=pf(A)
        if v0:return dict(axis=axis,obstruction='nondecomposable linear commutator coefficient',row_pair=(i,j),col_pair=(u,v),weights=(a,b),pfaffian=v0)
    # Each nonzero skew form has the span of u_a,v_b as its image.
    left=[intersect(im(A0[i][0]),im(A0[i][1])).shape[1] for i in range(2)]
    right=[intersect(im(A0[0][i]),im(A0[1][i])).shape[1] for i in range(2)]
    if 0 in left+right and all(np.any(a) for row in A0 for a in row):
        return dict(axis=axis,obstruction='row/column skew-support lines are disjoint',row_pair=(i,j),col_pair=(u,v),left=left,right=right)
    return dict(axis=axis,rank_two_planes='all tested Pfaffians zero',left=left,right=right,row_pair=(i,j),col_pair=(u,v))


def run(p):
    X=json.load(open(HERE/(Path(p).name.removesuffix('.txt.gz')+'-koszul-packet-rank-obstructions.json')))
    B=[q for q in X if len(q['ids'])==7 and q['span_dims']==[5,5,5] and q['koszul_lower']==6]
    ids={i for b in B for i in b['ids']};F={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in ids:F[i]=read(L)
    out=[]
    for q in B:
        T=local_tensor([F[i] for i in q['ids']]);R=[test(T,i) for i in range(3)];out.append(dict(ids=q['ids'],tests=R))
    print(dict(Counter(tuple(a.get('obstruction','not ruled out') for a in z['tests'] if a) for z in out)),flush=True)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-commutator-pfaffian.json')).write_text(json.dumps(out,indent=2))

if __name__=='__main__':run(sys.argv[1])
