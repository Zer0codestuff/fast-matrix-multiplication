#!/usr/bin/env python3
"""Independent exact check of the Clifford and conformal exterior identities."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

q=3
n=1<<q
def ident():return {(i,i):1 for i in range(n)}
def scale(M,k):return {p:x*k for p,x in M.items() if x*k}
def add(*Ms):
    C=defaultdict(int)
    for M in Ms:
        for p,x in M.items():C[p]+=x
    return {p:x for p,x in C.items() if x}
def trans(M):return {(j,i):x for (i,j),x in M.items()}
def mult(A,B):
    C=defaultdict(int); row=defaultdict(list)
    for (i,j),x in B.items():row[i].append((j,x))
    for (i,k),x in A.items():
        for j,y in row[k]:C[i,j]+=x*y
    return {p:x for p,x in C.items() if x}
def cliff(i):
    Z={}
    for col in range(n):
        low=(col&((1<<i)-1)).bit_count()
        val=((-1)**low)*(-1 if col>>i&1 else 1)
        Z[col^(1<<i),col]=val
    return Z
J=[cliff(i) for i in range(q)]
for i in range(q):
    assert trans(J[i])==scale(J[i],-1)
    assert mult(J[i],J[i])==scale(ident(),-1)
    for j in range(i):
        assert not add(mult(J[i],J[j]),mult(J[j],J[i]))
def conj(u):return add(*(scale(A,k) for A,k in zip(J,u)))
def gram_constant(M):
    G=mult(trans(M),M)
    s=G[0,0]
    assert s>0 and G==scale(ident(),s)
    return s
for a,u in [(0,[1,2,-3]),(2,[1,-3,Q(1,2)]),(Q(3,8),[0,-1,Q(1,16)])]:
    assert gram_constant(add(scale(ident(),a),conj(u)))==a*a+sum(x*x for x in u)
def unit_split(i,j):
    pi=list(range(n));pi[i],pi[j]=pi[j],pi[i]
    P={(pi[c],c):1 for c in range(n)}
    DP={(r,c):(-x if r==i else x) for (r,c),x in P.items()}
    return P,DP
for i,j in product(range(n),repeat=2):
    A,B=unit_split(i,j);assert gram_constant(A)==gram_constant(B)==1
    assert scale(add(A,scale(B,-1)),Q(1,2))=={(i,j):Q(1)}

def rank_one_exp(out,vecs,w):
    for (a,x),(b,y),(c,z) in product(*(v.items() for v in vecs)):out[a,b,c]+=x*y*z*w
def canon(M):
    k=min(M);v=M[k]
    return tuple(sorted((p,Q(x)/v) for p,x in M.items()))
runs=[]
for t0 in range(3):
    A=[scale(unit_split(i,(i+2)%n)[i%2],Q(i+1,2)) for i in range(t0,t0+3)]
    Us=[(1,2+t0,0),(-2,1,t0),(Q(1,16),-3,t0+1)]
    captured=defaultdict(Q);want=defaultdict(Q);rhs=[[],[],[]]
    feature=[mult(M,conj(U)) for M,U in zip(A,Us)]
    for node,w in enumerate((4,-6,4,-1),1):
        atom=[add(M,scale(F,node)) for M,F in zip(A,feature)]
        for idx,(M,B,U) in enumerate(zip(atom,A,Us)):
            assert gram_constant(M)==gram_constant(B)*(1+node*node*sum(x*x for x in U))
            rhs[idx].append(canon(M))
        rank_one_exp(captured,atom,w)
    rank_one_exp(want,A,1)
    assert {k:x for k,x in captured.items() if x}==dict(want)
    assert all(len(set(S))==4 for S in rhs)
    runs.append({'nonzero_target_coeffs':len(want),'expanded_seen_positions':len(captured)})
out={'side':n,'Clifford_generators':q,'coordinate_semidifferences_checked':n*n,'conformal_nodes_checked':36,'runs':runs,
     'scope':'Exact local identities; generic multi-anchor separation and source proofs are symbolic.'}
Path('audit-D776-conformal-stencil.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
