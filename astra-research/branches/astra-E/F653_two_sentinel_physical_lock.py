from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
import json
from F647_independent_D732_fingerprint_audit import actual, mu, D, tr, mul, subt, nt, trans

def det(A):return A[0]*A[3]-A[1]*A[2]
def inv(A):
    d=det(A)
    return A[3]/d,-A[1]/d,-A[2]/d,A[0]/d
def J(X,Y):
    V=mul(X,inv(Y))
    return tr(V)**2/det(V)
def matrixrank(rows):
    basis={}
    for u in rows:
        u={j:Q(q) for j,q in enumerate(u) if q}
        while u:
            j=min(u)
            if j not in basis:
                basis[j]={i:q/u[j] for i,q in u.items()}
                break
            v=basis[j]; k=u[j]
            u={i:d for i in v.keys()|u.keys() if (d:=u.get(i,0)-k*v.get(i,0))}
    return len(basis)
def cen_rank(P,Qm):
    units=tuple(tuple(Q(i==j) for i in range(D)) for j in range(D))
    cols=[tuple(x for L in (P,Qm) for x in subt(mul(X,L),mul(L,X))) for X in units]
    return matrixrank(zip(*cols))

def main():
    s=1;K=2;L=3*K+1;M=2*s+2
    rng=Random(653)
    params=[[tuple(Q(rng.randrange(-2007,2008)) for _ in range(D)) for _ in range(3)] for i in range(M)]
    rows=[]
    for i,X in enumerate(params):
        st=[actual(L,t,100*(i+1),X) for t in range(1,L+1)]
        for a,b,c in product(range(D),repeat=3):
            assert sum(A[a]*B[b]*C[c] for A,B,C in st)==0
        rows+=st
    fps=[mu(*r) for r in rows]
    assert len(set(fps))==len(fps) and not set(fps)&{0,1,-1,8}
    rays=[rows[L*i] for i in range(M)]
    assert all(det(X) for triple in rays for X in triple)
    check_pair=0
    for A,B in combinations(rays,2):
        Jv=[J(X,Y) for X,Y in zip(A,B)]
        assert len(set(Jv))==3
        assert cen_rank(mul(mul(A[0],A[1]),A[2]),mul(mul(B[0],B[1]),B[2]))==3
        U=(Q(1),Q(1),Q(0),Q(1));V=(Q(2),Q(1),Q(1),Q(1))
        for X,Y,k in zip(A,B,Jv):
            assert J(trans(X),trans(Y))==k
            XP=tuple(7*a for a in mul(mul(U,X),V))
            YP=tuple(-3*a for a in mul(mul(U,Y),V))
            assert J(XP,YP)==k
        check_pair+=1
    assert all(nt(A[k])!=nt(B[k]) for A,B in combinations(rows,2) for k in range(3))
    return dict(side=2,s=s,stencils=M,nodes=len(rows),full_null_checks=M*D**3,
                distinct_fingerprints=len(set(fps)),scalar_joint_centralizer_pairs=check_pair,
                incompatible_leg_ratio_profiles=check_pair,exact_only=True)
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
