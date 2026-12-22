#!/usr/bin/env python3
"""Independent finite checks for the C1011 Toeplitz companion."""
from itertools import product
import json

def rref(M, p):
    M = [[v % p for v in x] for x in M]
    if not M:
        return M, []
    rows, cols = len(M), len(M[0])
    piv = []
    for c in range(cols):
        i = len(piv)
        h = next((h for h in range(i, rows) if M[h][c]), None)
        if h is None:
            continue
        M[i], M[h] = M[h], M[i]
        m = M[i]
        a = pow(m[c], -1, p)
        for t in range(c, cols):
            m[t] = m[t]*a % p
        for j, v in enumerate(M):
            if j != i and (a := v[c]):
                for t in range(c, cols):
                    v[t] = (v[t]-a*m[t]) % p
        piv.append(c)
        if len(piv) == rows:
            break
    return M, piv

def rank(M, p):
    return len(rref(M,p)[1])

def unit(n,i):
    return [int(i == j) for j in range(n)]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def proj(p,d):
    for i in range(d):
        for v in product(range(p),repeat=d-i-1):
            yield (0,)*i+(1,)+v

def check(p,d, check_points):
    h = d-3
    assert 1 <= h < p
    # Row-major A basis: U fixed on each row.
    shifts = (0,1,3,2)
    vs = [sum((unit(d,s+t) for s in shifts),[]) for t in range(h)]
    factors = []
    for j,s in enumerate(shifts):
        for i in range(d):
            if not 0 <= i-s < h:
                factors.append((unit(d,i),unit(4,j)))
    for s in range(3):
        for t in range(1, h+1):
            rho=[pow(t,d-1-i,p) for i in range(d)]
            aa=[x-t*y for x,y in zip(unit(4,shifts.index(s)),unit(4,shifts.index(s+1)))]
            factors.append((rho,aa))
    E = [[a*x for a in aa for x in rho] for rho,aa in factors]
    rel = [rho for rho,_ in factors]
    r = len(E)
    assert r == 3*d+3
    assert rank(E,p) == r
    assert rank(vs,p) == h
    assert all(dot(x,y)%p == 0 for x in E for y in vs)
    assert rank(rel,p) == d
    assert all(rank(rel[:i]+rel[i+1:],p) == d for i in range(r))
    # A matrix for the actual long leg quotient: rows form the annihilator of im R.
    L,P = rref(list(map(list,zip(*rel))),p)
    F = [j for j in range(r) if j not in P]
    quot=[]
    for f in F:
        z=unit(r,f)
        for j,pp in enumerate(P):
            z[pp]=-L[j][f]%p
        quot.append(z)
    assert len(quot)==2*d+3 and rank(quot,p)==2*d+3
    assert all(any(z[i] for z in quot) for i in range(r))
    assert all(dot(z,col)%p==0 for z in quot for col in zip(*rel))
    # Euler: reorder the literal per-V / per-U pair of rows, no polynomial degree shortcut.
    for pairs in [[(0,2),(1,3)], [(0,1),(2,3)]]:
        C=[]
        for pair in pairs:
            for z in vs:
                C.append(sum((z[j*d:(j+1)*d] for j in pair),[]))
        assert rank(C,p)==2*h
    ctr=0
    if check_points:
        for x in proj(p,4):
            # Contract every kernel element against x; resulting map K->R must inject.
            W = [[sum(x[j]*z[j*d+t] for j in range(4)) for t in range(d)] for z in vs]
            assert rank(W,p)==h
            ctr+=1
        assert ctr==p**3+p**2+p+1
    # Directly enumerate projective pencils when small; rank exactly four.
    checked=0
    if p**h<=10000:
        for scale in proj(p,h):
            M=[[sum(a*z[j*d+t] for a,z in zip(scale,vs)) for t in range(d)] for j in range(4)]
            assert rank(M,p)==4
            checked+=1
    return dict(p=p,d=d,r=r,annihilator_rank=r,kernel_dim=h,
                original_span_rank=r,full_width6=3*d+22,
                physical_quotient_dim=len(quot),coordinate_deletions=r,
                euler_ranks=[2*h,2*h],projective_fibers=ctr,
                projective_pencils=checked)

if __name__=="__main__":
    tests=[(2,4,True),(3,4,True),(3,5,True),(5,7,True),
           (7,4,True),(7,6,True),(7,9,True),(11,12,True),
           (101,4,False),(101,15,False)]
    results=[check(*t) for t in tests]
    print(json.dumps(results,indent=2))
    print("ALL PASS")
