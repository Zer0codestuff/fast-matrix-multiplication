"""Marked-pair orbit audit of all independently deformed E20 ordinary pairs."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import lru_cache as memo
from itertools import permutations,product
from pathlib import Path
from time import perf_counter
import gzip,json,sys
import numpy as np
from flint import fmpq,fmpq_mat
from merge_weighted_pairs_exact import load,read,normalize,norm
from scout_multimarked_orbit_pair_kernel import reads,coords
from replay_global_pair_kernel import remaining
from obstruction_collision_packet_ranks import P,basis
from compressed_multimark_rank import rank
HERE=Path(__file__).resolve().parent

def mat(A):return fmpq_mat([[fmpq(x.numerator,x.denominator) if isinstance(x,F) else fmpq(x) for x in q] for q in A])

def exact_aux_rank(j,Q,D,marks):
    a,b=(j+1)%3,(j+2)%3;X,Y=D[a],D[b];stop=6+marks
    @memo(240000)
    def row(u,v):
        c1,s,c2,t=X[u];c3,x,c4,y=Y[v];W={}
        S,T,X0,Y0=(z if z<stop else W.setdefault(z,stop+len(W)) for z in (s,t,x,y))
        return c1+2*S+32*(c2+2*T)+1024*(c3+2*X0)+32768*(c4+2*Y0)
    A=defaultdict(dict)
    for k,(T,forms,src,n0) in enumerate(Q):
        M=defaultdict(int)
        for u,w in forms[a]:
            for v,z in forms[b]:M[row(u,v)]+=w*z
        for r,v in M.items():
            if v:A[r][k]=v
    n=len(Q);keys=sorted(A);W=[[A[k].get(i,0) for i in range(n)] for k in keys]
    I=basis(W);J=basis(list(zip(*(W[i] for i in I))));m=len(J);assert m==len(I)
    B0=mat([[W[i][k] for k in J] for i in I]);Inv=B0.inv();U=Inv*mat([W[i] for i in I])
    X=[{k:F(int(U[j,k].numerator),int(U[j,k].denominator)) for k in range(n) if U[j,k]} for j in range(m)]
    for k in keys:
        v=defaultdict(F)
        for t,j0 in enumerate(J):
            z=A[k].get(j0,0)
            if z:
                for j,q in X[t].items():v[j]+=z*q
        assert all(v.get(i,0)==A[k].get(i,0) for i in set(v)|set(A[k]))
    return dict(columns=n,rank=m,exact_rows=len(A))

def run(marks):
    t0=perf_counter();d=27;s=json.load(open(HERE/'d27-E20-two-anchor-edge-swap-closed-family.json'));I=set(s['ids']);R=remaining(d);G={}
    with gzip.open(HERE/s['source'],'rt') as f:
        shape,n=load(f)
        for i,L0 in enumerate(f):
            if i in I:G[i]=read(L0)[1]
    Q,S=reads(d,s['source'].removesuffix('.txt.gz'),marks);D=coords(d,S);out=[];Z=[{a:k for k,a in enumerate(r)} for r in R]
    H=set(range(5,d-1));M=set(range(5,5+marks));u0=min(H-M);u1=u0+1
    choices=[(x,y) for x,y in permutations(sorted(M|{u0}),2)]+[(u0,u1)];assert len(choices)==marks*marks+marks+1
    for j in range(3):
        aux={}
        for u,v in choices:
            rename={5:u,6:v};rename.update(zip(sorted(H-{5,6}),sorted(H-{u,v})))
            def swap(z):
                k,w=divmod(z,d);return k*d+rename.get(w,w)
            F0=[tuple(Z[k][swap(a)]*len(R[(k+1)%3])+Z[(k+1)%3][swap(b)] for a,b in product(R[k],R[(k+1)%3])) for k in range(3)]
            for p,E in enumerate(s['directions']):
                for i,k,H0 in E:
                    if k==j:continue
                    V=list(G[i]);_,X=normalize({a:F(b) for a,b in H0});V[k]=tuple(X);a,b=(j+1)%3,(j+2)%3
                    V=[norm(tuple(sorted((F0[l][z],c) for z,c in U)))[0] if l!=j else () for l,U in enumerate(V)]
                    key=(V[a],V[b]);name=('aux',str((p,i,k,u,v)),())
                    if key not in aux:aux[key]=(name,V,i,1)
        V=list(aux.values());B=exact_aux_rank(j,V,D,marks);print('auxiliary rank',j,B,'secs',round(perf_counter()-t0,1),flush=True)
        M=rank(j,marks,Q+V,D);target=(marks*marks+marks+1)*(4 if j==1 else 1);xz=len(Q)+B['rank']-M['rank_lower_bound']
        row=dict(mode=j,marks=marks,original_columns=len(Q),aux=B,combined=M,projection_old_intersection_upper=xz,expected_from_local=target)
        out.append(row);print(row,'secs',round(perf_counter()-t0,1),flush=True)
        (HERE/f'd27-global-E20-independent-edge-deformation-audit-{marks}marks.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 3)
