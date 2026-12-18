"""One exact non-flip direction of the universal edge-pair tensor."""
from collections import defaultdict,Counter
from itertools import product,combinations,permutations
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
import json
import numpy as np
from flint import nmod_mat
from sympy import Poly,QQ,symbols
from edge_pair_abstract import TR,S,s,neg
from edge_pair_collision_beam import canonical,delta,merge
from obstruction_collision_packet_ranks import P
HERE=Path(__file__).resolve().parent
ZERO=(0,)*13
CH={1:(0,S),3:(0,neg(S)),5:(0,s),7:(0,neg(s))}
# TR[1][0] = -u, TR[3][0] = -p, TR[5][0] = -U, TR[7][0] = -P.

def raw(a):
    out=[]
    for i,T in enumerate(TR):
        U=list(T)
        if i in CH:
            c,v=CH[i];U[c]=tuple(x+a*y for x,y in zip(U[c],v))
        for k in range(3):out.append((F(1),*tuple(U[k:]+U[:k])))
    return out

def affine():
    X,Y=raw(0),raw(1)
    return [[(v,tuple(b-a for a,b in zip(v,w))) for v,w in zip(U[1:],V[1:])] for U,V in zip(X,Y)]

def diagnose(t):
    T=raw(t);A=canonical(T);n,r=13,len(T);N=3*n*r
    J=np.zeros((n**3,N),dtype=np.int64)
    def ix(i,j,k):return (3*i+j)*n+k
    def m(x):q=F(x);return q.numerator*pow(q.denominator,-1,P)%P
    for i,(w,*A0) in enumerate(T):
        for j,k in product(range(3),range(n)):
            H=A0.copy();H[j]=tuple(int(k==l) for l in range(n));d=m(w)
            J[:,ix(i,j,k)]=(d*(np.einsum('u,v,w->uvw',*(np.array(list(map(m,t)),dtype=np.int64) for t in H))%P)).ravel()%P
    rank=nmod_mat(J.tolist(),P).rank()
    profiles=[]
    for j in range(1,4):
        B=Counter(a[j] for a in A);profiles.append(dict(atoms=len(B),nontrivial=[v for v in B.values() if v>1]))
    return dict(parameter=str(t),Jacobian_rank_lower=rank,nullity_upper=N-rank,collisions=profiles,canonical_terms=len(A),merge_exists=merge(A) is not None)

def run():
    x=symbols('a');T=affine();special=set();baseline=canonical(raw(0))
    assert not delta(baseline,canonical(raw(1))) and not delta(baseline,canonical(raw(2)))
    S=[]
    for i,j in combinations(range(len(T)),2):
        for k in range(3):
            (a,b),(c,d)=T[i][k],T[j][k];q=[]
            for l,m in combinations(range(13),2):
                U=a[l]*c[m]-c[l]*a[m];V=a[l]*d[m]+b[l]*c[m]-c[l]*b[m]-d[l]*a[m];W=b[l]*d[m]-d[l]*b[m]
                if U or V or W:q.append((U,V,W))
            if not q:continue
            u,v,w=q[0];r=Poly(u+v*x+w*x*x,x,domain=QQ).ground_roots()
            for h in r:
                if all(U+V*h+W*h*h==0 for U,V,W in q):special.add(F(int(h.p),int(h.q)));S.append((i,j,k,str(h)))
    P0=set(map(F,range(-10,11)))|special|{F(j,k) for k in (2,3) for j in (-3,-2,-1,1,2,3)}
    before=perf_counter();data=[]
    print('all nonpermanent collision roots',sorted(map(str,special)),flush=True)
    for t in sorted(P0):
        q=diagnose(t);data.append(q)
        print(q,'sec',round(perf_counter()-before,1),flush=True)
    (HERE/'abstract-edge-pair-hidden-exact-deformation.json').write_text(json.dumps(dict(special_collisions=S,parameters=data),indent=2))
if __name__=='__main__':run()
