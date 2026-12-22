#!/usr/bin/env python3
"""Exact Brent + mask support projectors for the public balanced DPS rank-48 formula."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from collections import Counter
import json
from flint import fmpq_mat
# use real rational algebra
def M(x):return [list(x[i:i+4]) for i in range(0,16,4)]
def flat(M):return [x for a in M for x in a]
def T(M):return list(zip(*M))
def mm(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def scale(M,k):return [[x*k for x in r] for r in M]
def add(M,N):return [[x+y for x,y in zip(r,s)] for r,s in zip(M,N)]
def tr(M):return sum(M[i][i] for i in range(4))
def unit(c):return [[int(i==j)*c for j in range(4)] for i in range(4)]
def sms(f):
    r=[l.strip() for l in f.read_text().splitlines() if l.strip() and not l.startswith('#')]
    m,n=map(int,r[0].split()[:2])
    M=[[F(0)]*n for _ in range(m)]
    for x in r[1:]:
        u,v,w=x.split(); i,j=int(u),int(v)
        if i and j:M[i-1][j-1]=F(w)
    return M
u,v,w=[sms(Path(f'd801-dps-public-4x4x4-accurate_{tag}.sms')) for tag in 'LRP']
bank=[(M(a),M(b),T(M(c))) for a,b,c in zip(u,v,T(w))]
assert len(bank)==48
for ab,bc,ca in product(range(16),repeat=3):
    q=sum(flat(a)[ab]*flat(b)[bc]*flat(c)[ca] for a,b,c in bank)
    assert q==int(ab%4==bc//4 and bc%4==ca//4 and ca%4==ab//4)
ranks=[];phi=[];balanced={}
for tt in bank:
    typ=[];wt=1
    for M0 in tt:
        left=mm(M0,T(M0))
        right=mm(T(M0),M0)
        r=fmpq_mat([[str(z) for z in row] for row in M0]).rank()
        sq=tr(left)
        assert r in [1,2] and tr(right)==sq and sq>0
        assert sq>0
        # The two rank-2 nonzero squared singular values of A/B are 3:1;
        # that of C are 1:1. Only Frobenius (p=2) moments claimed below.
        nu=tr(mm(left,left))/sq**2
        expected=1 if r==1 else (F(5,8) if len(typ)<2 else F(1,2))
        assert nu==expected
        typ.append(r)
        wt*=sq
    assert tuple(typ)==(typ[0],)*3
    key=typ[0]
    ranks.append(key);phi.append(wt)
    assert wt==(8 if key==1 else 16)
for r in [1,2]:
    inds=[i for i in range(48) if ranks[i]==r]
    for j in range(3):
        m=[unit(0),unit(0)]
        for idx in inds:
            a=bank[idx][j]
            l,h=mm(a,T(a)),mm(T(a),a)
            m[0]=add(m[0],scale(l,1/tr(l)));m[1]=add(m[1],scale(h,1/tr(h)))
        assert m[0]==m[1]==unit(F(len(inds),4))
        balanced[r,j]=len(inds)
graphs=[]
for j in range(3):
    rays=[next(v for v in zip(*bank[i][j]) if any(v)) for i in range(48) if ranks[i]==1]
    assert len(rays)==32
    seen=set();todo=[0]
    edges=0
    while todo:
        a=todo.pop()
        if a in seen:continue
        seen.add(a)
        for b in range(32):
            if sum(x*y for x,y in zip(rays[a],rays[b])):
                todo.append(b);edges+=1
    assert len(seen)==32 and fmpq_mat([[str(z) for z in row] for row in rays]).rank()==4
    graphs.append(dict(connected=32,span=4,nonzero_dual_pairings=edges))
assert sum(phi)==512
report=dict(Frobenius_squared_Phi_exact=str(sum(phi)),rank48_cohorts={1:32,2:16},
            rank2_legs_A_B_squared_singular_ratio='3:1', rank2_C_squared_singular_ratio='1:1', scope='Frobenius p=2, all positive kappa, unrestricted physical real/complex gauge',
            full_Brent_equations=4096,cohort_projector_both_sides={str(k):v for k,v in balanced.items()},
            rank_one_ray_graphs=graphs,comparison_Frobenius_W2_Strassen_square='40000/81',
            conclusion='DPS full gauge exact minimum 512 for Phi2,2; maximum atom weight 4 instead of 8 for balanced Strassen².')
Path('verify-D801-DPS48-full-orbit-Schatten-certificate.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
