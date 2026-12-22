#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools,json,random

def rank(rows,p):
    bank={}
    for row in rows:
        rr=list(row)
        for k in range(len(rr)):
            x=rr[k]
            if not x: continue
            if k not in bank:
                bank[k]=[v*pow(x,-1,p)%p for v in rr]
                break
            rr=[(v-x*u)%p for v,u in zip(rr,bank[k])]
    return len(bank)

def matvec(mat,v,p):
    return [sum(x*y for x,y in zip(row,v))%p for row in mat]

def kronecker_polar_Z(z,b,p):
    a,c=len(z),len(z[0])
    x=list(itertools.product(range(a),range(b)))
    y=list(itertools.product(range(b),range(c)))
    M=[[z[i][o] if j==k else 0 for k,o in y] for i,j in x]
    P=[([0]*len(x))+row for row in M]+[
        [M[i][j] for i in range(len(x))]+([0]*len(y)) for j in range(len(y))]
    return P

rng=random.Random(263)
polar=gate_pairs=0
for p in (2,3,5):
    for a,b,c in ((1,1,1),(2,3,2),(2,1,4),(3,2,2),(3,2,3)):
        for _ in range(32):
            z=[[rng.randrange(p) for _ in range(c)] for i in range(a)]
            assert rank(kronecker_polar_Z(z,b,p),p)==2*b*rank(z,p)
            polar+=1
    for _ in range(128):
        f=[rng.randrange(p) for k in range(9)]
        g=[rng.randrange(p) for k in range(9)]
        assert rank([[(fi*gj+gi*fj)%p for fj,gj in zip(f,g)] for fi,gi in zip(f,g)],p)<=2
        gate_pairs+=1

# Test the coefficient restriction in arbitrary transformed bases: sparse
# independent nonsingular 2-spaces found by direct search, not by formal P.
fixtures=0; smallest=[]
for p,n,t in ((2,4,2),(3,5,2)):
    N=n*n
    D=n*(p**t-1)//(p-1)
    assert D<N
    for _ in range(64):
        while True:
            B=[[rng.randrange(p) for _ in range(N)] for _ in range(N)]
            if rank(B,p)==N: break
        for trial in range(512):
            J=rng.sample(range(N),D)
            vals=[[rng.randrange(p) for _ in J] for _ in range(t)]
            linear=[matvec([[B[k][i] for k in J] for i in range(N)],v,p) for v in vals]
            if all(rank([tuple((co[0]*linear[0][i*n+j]+co[1]*linear[1][i*n+j])%p
                               for j in range(n)) for i in range(n)],p)==n
                   for co in [(0,1)]+[(1,z) for z in range(p)]): break
        else: raise AssertionError((p,n,"no found sparse fixture"))
        support=len({j for k,j in enumerate(J) if any(v[k] for v in vals)})
        assert support<=D
        smallest.append(support)
        fixtures+=1

# Rounded nearest powers: test the exact integer squared comparison.
bound_rows=[]
for p in (2,3,5,7,11):
    for n in range(1,1000):
        t=min(range(1,n+1),key=lambda t: p**t+Q(p*n,p**t))
        v=p**t
        assert Q(1,p)<=Q(v*v,p*n)<=p
        d=Q(n*(v-1),p-1)
        low=n*n-d+Q(p,p-1)*n*n*(1-Q(1,v))
        # Algebraic lower bound rearranged and squared; no float.
        loss=(2+Q(1,p-1))*n*n+Q(n,p-1)-low
        assert loss**2 <= Q(p+1,p-1)**2*n**3
        if n in (16,256):
            bound_rows.append(dict(q=p,n=n,t=t,lower=str(low)))

print(json.dumps(dict(status='PASS',matrix_polar_rank_checks=polar,gate_polar_rank_checks=gate_pairs,
                      sparse_nonsingular_plane_fixtures=fixtures,sparse_support_range=[min(smallest),max(smallest)],
                      nearest_power_checks=4995,illustrations=bound_rows),indent=2))
