"""Describe commutator image/row support before singular extension attempts."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import gzip,json,sys
import numpy as np
from merge_weighted_pairs_exact import load,read
from obstruction_collision_packet_ranks import basis,inv
from commuting_extension_scout import im,intersect
from koszul_collision_packet_bounds import local_tensor
HERE=Path(__file__).resolve().parent
P=10000019


def inst(T,axis):
    n=T.shape[0];A=T.transpose(axis,(axis+1)%3,(axis+2)%3);rng=Random(107+axis)
    for _ in range(10):
        W=np.array([[rng.randrange(10) for q in range(n)] for i in range(n)],dtype='int64')
        if len(basis(W))!=n:continue
        M=(W@A.reshape(n,-1)%P).reshape(n,n,n);N=inv(M[0]);
        if N is not None:return M[1:]@N%P,W
    return None,None


def geom(T,axis):
    Z,_=inst(T,axis)
    if Z is None:return None
    n=Z.shape[1];k=len(Z);C={(i,j):(Z[i]@Z[j]-Z[j]@Z[i])%P for i,j in combinations(range(k),2)}
    rr=[len(basis(A)) for A in C.values()];U=[im(A) for A in C.values()];V=[im(A.T) for A in C.values()]
    Q=im(np.column_stack(U));R=im(np.column_stack(V));out=dict(ranks=rr,total_image_dimension=Q.shape[1],total_row_dimension=R.shape[1])
    if len(Q.T)==1:
        u=Q[:,0];h=next(i for i,v in enumerate(u) if v);p=pow(int(u[h]),-1,P);out['rho_u']=list(map(int,(((np.array([A[h] for A in C.values()])*p)%P)@u)%P))
    if len(R.T)==1:
        v=R[:,0];h=next(i for i,z in enumerate(v) if z);p=pow(int(v[h]),-1,P);out['v_rho']=list(map(int,((np.array([A[:,h] for A in C.values()])*p)%P)@v%P))
    return out


def run(p):
    X=json.load(open(HERE/(Path(p).name.removesuffix('.txt.gz')+'-koszul-packet-rank-obstructions.json')))
    B=[q for q in X if len(q['ids'])==7 and q['span_dims']==[5,5,5] and q['koszul_lower']==6]
    ids={i for b in B for i in b['ids']};F={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in ids:F[i]=read(L)
    out=[];C=Counter()
    for q in B:
        T=local_tensor([F[i] for i in q['ids']]);R=[geom(T,axis) for axis in range(3)];out.append(dict(ids=q['ids'],geometry=R));C[json.dumps(R)]+=1
    for a,b in C.items():print(a,b,flush=True)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-commutator-geometry.json')).write_text(json.dumps(out,indent=2))

if __name__=='__main__':run(sys.argv[1])
