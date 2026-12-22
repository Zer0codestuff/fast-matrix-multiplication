from itertools import combinations, product
from math import comb
from collections import defaultdict
import json

p=10007; N=35; r=30; K=2; L=3*K+1; s=1; M=2*s+2
J=tuple(range(14,14+K*(K+1)))
SA=(0,2,4); SC=(6,8,10)
assert min(J)>max(SC)+1 and r not in J and r+1 not in J and r-1 not in J
def add(*matrices):
    R=defaultdict(int)
    for X in matrices:
        for i,v in X.items():R[i]+=v
    return {i:x%p for i,x in R.items() if x%p}
def sc(k,A):return {i:k*x%p for i,x in A.items() if k*x%p}
def mul(A,B):
    C=defaultdict(int)
    rows=defaultdict(dict)
    for (j,k),x in B.items():rows[j][k]=x
    for (i,j),v in A.items():
        for k,w in rows[j].items():C[i,k]+=v*w
    return {i:x%p for i,x in C.items() if x%p}
def tr(A):return sum(A.get((i,i),0) for i in range(N))%p
def rank(A):
    basis={}
    for i in range(N):
        u={j:x for (a,j),x in A.items() if a==i}
        while u:
            j=min(u)
            if j not in basis:
                a=pow(u[j],-1,p)
                basis[j]={k:v*a%p for k,v in u.items()}
                break
            v=basis[j]; a=u[j]
            u={k:d for k in u.keys()|v.keys() if (d:=(u.get(k,0)-a*v.get(k,0))%p)}
    return len(basis)
I={(i,i):1 for i in range(N)}; S={((i+1)%N,i):1 for i in range(N)}
EA={(SA[0],SA[0]+1):1}; EB={(i,i+1):1 for i in SA[1:]}
DC={(i,i):1 for i in SC}; DT={(i,i):1 for i in SA+SC}
assert mul(add(EA,EB),S)=={(i,i):1 for i in SA}
def raw(x):return add(I,sc(x,EA)),add(I,sc(x,EB)),add(S,sc(x,DC))
def feature(g,t):
    # Base-field toy with distinct labels, each coordinate repeated K+1 times.
    coeff=tuple(pow(g+t,j,p) for j in range(K) for _ in range(K+1))
    return {(r,j):v for j,v in zip(J,coeff) if v}
def node(x,g,t,weight=True):
    A,B,C=raw(x); F=feature(g,t)
    A=add(A,F);B=add(B,F);C=add(C,sc(-2,mul(F,S)))
    if not weight:return A,B,C
    wt=(-1)**(t+1)*comb(L,t)
    return sc(wt*t,A),sc(t,B),sc(t,C)

scalars=[]; used=set()
weights=[((-1)**(u+1)*comb(L,u)*u**3*6)%p for u in range(1,L+1)]
assert weights[0] and weights[0] not in weights[1:]
for x in range(1,p):
    new=[x*w%p for w in weights]
    if new[0] not in used and all(y[0] not in new for y in scalars):
        scalars.append(new);used.update(new)
    if len(scalars)==M:break
assert len(scalars)==M
xs=[a[0]*pow(weights[0],-1,p)%p for a in scalars]
nodes=[]; slices=[]; matrices=0
for i,x in enumerate(xs):
    count=defaultdict(int)
    for t in range(1,L+1):
        A,B,C=node(x,100*(i+1),t,weight=False)
        P=mul(mul(A,B),C)
        assert P==add(S,sc(x,DT))
        assert all(rank(X)==N for X in (A,B,C))
        matrices+=3
        X,Y,Z=node(x,100*(i+1),t)
        assert tr(mul(mul(X,Y),Z))==scalars[i][t-1]
        if t==1:nodes.append((X,Y,Z))
        for (u,a),(v,b),(w,c) in product(X.items(),Y.items(),Z.items()):count[u,v,w]+=a*b*c
    assert all(v%p==0 for v in count.values())
    slices.append(len(count))
assert [l for l in range(N) if {((i+l)%N) for i in SA+SC}==set(SA+SC)]==[0]
for A,B in combinations(nodes,2):
    # t=1 weights are identical nonzero in all sentinel stencils.
    assert [rank(add(X,sc(-1,Y))) for X,Y in zip(A,B)]==[2,3,4]
print(json.dumps(dict(p=p,N=N,K=K,s=s,stencils=M,nodes=M*L,full_rank_factor_tests=matrices,
                      pairwise_leg_distinctions=M*(M-1)//2,unique_t1_traces=[z[0] for z in scalars],
                      null_sparse_tensor_support_sizes=slices,
                      scalar_circulant_shift_support=[0]),indent=2,sort_keys=True))
