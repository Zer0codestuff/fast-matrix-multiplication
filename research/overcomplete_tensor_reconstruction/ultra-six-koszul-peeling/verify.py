#!/usr/bin/env python3
"""Exhaustive projective-plane replays from observable tensor slices."""
import itertools
import json
from pathlib import Path
import random
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MOD = runpy.run_path(str(HERE.parent / 'ultra-six-koszul-gap' / 'verify.py'))
inv, blocks, scalar, mul, transpose = (MOD[x] for x in ('inv', 'blocks', 'scalar', 'mul', 'transpose'))


def echelon(a, p):
    a = [row[:] for row in a]
    piv = []
    for c in range(len(a[0])):
        r = len(piv)
        h = next((h for h in range(r, len(a)) if a[h][c] % p), None)
        if h is None:
            continue
        a[h], a[r] = a[r], a[h]
        k = pow(a[r][c] % p, -1, p)
        a[r] = [x*k % p for x in a[r]]
        for j in range(r+1, len(a)):
            f = a[j][c]
            if f:
                a[j] = [(x-f*y) % p for x, y in zip(a[j], a[r])]
        piv.append(c)
        if len(piv) == len(a):
            break
    return a, piv


def kernel(a, p):
    rows, piv = echelon(a, p)
    out = []
    for j in range(len(rows[0])):
        if j in piv:
            continue
        v = [0]*len(rows[0])
        v[j] = 1
        for i, lead in reversed(list(enumerate(piv))):
            v[lead] = -sum(x*y for x, y in zip(rows[i][lead+1:], v[lead+1:])) % p
        out.append(v)
    return out


def scan(executable, annihilator, n, p):
    rows = [' '.join(map(str,row)) for row in annihilator]
    proc = subprocess.run([executable], input=f'{p} {n} {len(rows)}\n'+'\n'.join(rows)+'\n',
                          text=True, capture_output=True, check=True)
    ans = {}
    for line in proc.stdout.splitlines():
        x = tuple(map(int,line.split()))
        ans.setdefault(x[:3],[]).append(x[3:])
    return ans


def points(basis,p):
    d=len(basis)
    for i in range(d):
        for suffix in itertools.product(range(p), repeat=d-i-1):
            factors=(0,)*i+(1,)+suffix
            yield [sum(t*u for t,u in zip(factors,c)) % p for c in zip(*basis)]


def normal(row,p):
    s=pow(next(x for x in row if x),-1,p)
    return tuple(s*x % p for x in row)


def koszul(t,p):
    a,b,c=t
    z=[[0]*len(a) for _ in a]
    def neg(m):
        return scalar(m,-1,p)
    return blocks([[z,neg(c),b],[c,z,neg(a)],[neg(b),a,z]])


def slice_from_terms(terms,n,p):
    return [[[sum(alpha[h]*b[i]*c[j]*s for alpha,b,c,s in terms) % p
              for j in range(n)] for i in range(n)] for h in range(3)]


def replay(executable,k,p,seed):
    n,r=4*k-1,5*k-1
    rand=random.Random(seed)
    alphas=set()
    planted=[]
    while len(planted)<r:
        a=normal([1,rand.randrange(p),rand.randrange(p)],p)
        if a not in alphas:
            planted.append((a,[rand.randrange(p) for _ in range(n)],
                              [rand.randrange(p) for _ in range(n)],1))
            alphas.add(a)
    t=slice_from_terms(planted,n,p)
    f=koszul(t,p)
    cols=echelon(f,p)[1]
    rows=echelon([[row[i] for row in f] for i in cols],p)[1]
    assert len(rows)==len(cols)==2*r
    qi=inv([[f[i][j] for j in cols] for i in rows],p)
    bi=scan(executable,kernel(transpose(f),p),n,p)
    ci=scan(executable,kernel(f,p),n,p)
    recovered = []
    tested_pairs=0
    for a in sorted(set(bi)&set(ci)):
        pivot=next(i for i,v in enumerate(a) if v)
        complement=[j for j in range(3) if j!=pivot]
        lams=[[((i==j)-a[j]*(i==pivot)) % p for i in range(3)] for j in complement]
        for b in points(bi[a],p):
            xb=[[lam[i//n]*b[i%n] % p for i in rows] for lam in lams]
            xbm=transpose(mul(qi,transpose(xb),p))
            for c in points(ci[a],p):
                tested_pairs += 1
                yc=[[lam[j//n]*c[j%n] % p for j in cols] for lam in lams]
                pair=mul(xbm,transpose(yc),p)
                if pair[0][0] or pair[1][1] or (pair[0][1]+pair[1][0]) % p or not pair[0][1]:
                    continue
                cross=[[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]]
                scale=pow(cross[complement[0]][complement[1]]*pair[0][1] % p,-1,p)
                recovered.append((a,b,c,scale))
    plant_projective={(a,normal(b,p),normal(c,p)) for a,b,c,_ in planted}
    recovered_projective={(a,normal(b,p),normal(c,p)) for a,b,c,_ in recovered}
    assert recovered_projective==plant_projective and len(recovered)==r
    assert slice_from_terms(recovered,n,p)==t
    removed=slice_from_terms(recovered[1:],n,p)
    assert len(echelon(koszul(removed,p),p)[1])==2*r-2
    return dict(n=n,k=k,r=r,prime=p,seed=seed,points_per_side=p*p+p+1,pairs_tested=tested_pairs,
                terms=len(recovered),coefficients=3*n*n,after_removal=2*r-2,
                left_excess=sum(len(u)-1 for u in bi.values()),right_excess=sum(len(u)-1 for u in ci.values()))


if __name__=='__main__':
    executable = str(Path(sys.argv[1]).resolve())
    print(json.dumps([replay(executable,k,p,s) for k,p,s in ((4,19,2023),(5,23,3023),(12,31,5023),(13,37,6023),(15,41,7023))],indent=2))
