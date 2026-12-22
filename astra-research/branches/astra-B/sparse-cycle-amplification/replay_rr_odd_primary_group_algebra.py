#!/usr/bin/env python3
"""Odd prime p-primary fixed matrix convolution, generalized from p=3."""
from itertools import product,combinations
from random import Random
from math import comb,factorial,prod
from pathlib import Path
import json

def replay(p,D,b):
    q=p**b
    G=tuple(product(range(p),repeat=D))
    targets,inner,columns=2,2,3
    rgen=Random(519323+23*p+D+9*b)
    K={u:[rgen.randrange(q) for _ in range(targets*inner)] for u in G}
    F={u:[rgen.randrange(q) for _ in range(inner*columns)] for u in G}
    def madd(A,B,s=1):return [(x+s*y)%q for x,y in zip(A,B)]
    def mm(A,B):
        return [sum(A[t*inner+e]*B[e*columns+i] for e in range(inner))%q
                 for t,i in product(range(targets),range(columns))]
    def transform(A,D0,c):
        A={i:j[:] for i,j in A.items()}
        for z in range(D0):
            for a in list(A):
                if a[z]:continue
                addr=[a[:z]+(i,)+a[z+1:] for i in range(p)]
                old=[A[i] for i in addr]
                for i,u in enumerate(addr):
                    A[u]=[sum(c(i,j)*v[h] for j,v in enumerate(old))%q for h in range(len(old[0]))]
        return A
    direct={u:[0]*(targets*columns) for u in G}
    for a,b0 in product(G,repeat=2):
        u=tuple((x+y)%p for x,y in zip(a,b0))
        direct[u]=madd(direct[u],mm(K[a],F[b0]))
    gn=lambda i,j:comb(j,i)
    ng=lambda i,j:(-1)**(j-i)*comb(j,i) if j>=i else 0
    A=transform(K,D,gn); B=transform(F,D,gn)
    rel=[0]+[-comb(p,i) for i in range(1,p)]
    rem=[[int(i==j) for i in range(p)] for j in range(p)]
    for j in range(p,2*p-1):
        v=rem[-1]
        rem.append([((v[i-1] if i else 0)+v[-1]*rel[i])%q for i in range(p)])
    assert all(not c%p for v in rem[p:] for c in v)
    def truncated(K,F,d):
        G0=tuple(K)
        rz=(p-1)*d+1
        def ranks(X,w):
            Y={u:[0]*(w*rz) for u in G0}
            for u in G0:
                fac=prod(factorial(i) for i in u)
                for i,x in enumerate(X[u]):
                    Y[u][w*sum(u)+i]=fac*x%q
            return transform(Y,d,comb)
        K=ranks(K,targets*inner);F=ranks(F,inner*columns)
        s=targets*columns; out={}
        for u in G0:
            z=[0]*(s*rz)
            for i in range(rz):
                for j in range(rz-i):
                    x=targets*inner;y=inner*columns
                    v=mm(K[u][i*x:(i+1)*x],F[u][j*y:(j+1)*y])
                    for l,e in enumerate(v):z[(i+j)*s+l]=(z[(i+j)*s+l]+e)%q
            out[u]=z
        out=transform(out,d,lambda i,j:(-1)**(i-j)*comb(i,j) if i>=j else 0)
        return {u:[x*pow(prod(factorial(i) for i in u),-1,q)%q
                   for x in out[u][s*sum(u):s*(sum(u)+1)]] for u in G0}
    out={u:[0]*(targets*columns) for u in G}; count=0
    pairs=[(i,j) for i,j in product(range(p),repeat=2) if i+j>=p]
    for sz in range(min(b,D+1)):
        for J in combinations(range(D),sz):
            free=[i for i in range(D) if i not in J]
            G0=tuple(product(range(p),repeat=len(free)))
            scatter=lambda j,u:tuple((dict(zip(J,j))|dict(zip(free,u)))[i] for i in range(D))
            for pairs_j in product(pairs,repeat=sz):
                a,beta=zip(*pairs_j) if pairs_j else ((),())
                cof=truncated({u:A[scatter(a,u)] for u in G0},
                              {u:B[scatter(beta,u)] for u in G0},len(free))
                for j in product(range(p),repeat=sz):
                    sc=prod(rem[i0+i1][r] for (i0,i1),r in zip(pairs_j,j))%q
                    if sc:
                        for u,v in cof.items():
                            u0=scatter(j,u);out[u0]=madd(out[u0],v,sc)
                count+=1
    assert transform(out,D,ng)==direct
    return dict(p=p,D=D,modulus=q,overflow_slices=count,exact_output_coefficients=len(G)*targets*columns)

out={"replays":[replay(p,D,b) for p,D,b in ((5,2,1),(5,3,2),(5,2,3),(7,2,2),(11,1,3))]}
Path(__file__).with_name("RR-ODD-PRIMARY-GROUP-ALGEBRA-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
