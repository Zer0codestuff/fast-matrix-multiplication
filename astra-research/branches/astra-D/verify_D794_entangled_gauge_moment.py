#!/usr/bin/env python3
"""Exact moment tensorization and a non-product GL4 gauge replay."""
from pathlib import Path
src=Path('audit_D786_strassen_sharp_schatten.py').read_text().split('# Break the equality',1)[0]
exec(src)
from collections import defaultdict

def kron(X,Y):
    r,s=len(Y),len(Y[0])
    return [[X[i//r][j//s]*Y[i%r][j%s] for j in range(len(X[0])*s)] for i in range(len(X)*r)]
def gram(X,role):return mm(X,T(X)) if role==0 else mm(T(X),X)
def gp(X,role):
    f=sqF(X)
    return [[x/f for x in row] for row in gram(X,role)]
def II(n):return [[K(int(i==j)) for j in range(n)] for i in range(n)]
def add(X,Y):return [[x+y for x,y in zip(a,b)] for a,b in zip(X,Y)]
def sub(X,Y):return [[x-y for x,y in zip(a,b)] for a,b in zip(X,Y)]
def scale(X,c):return [[x*c for x in row] for row in X]
def tr(X):return sum(X[j][j] for j in range(len(X)))
def matkey(a):return tuple(tuple(str(v) for v in x) for x in a)
def rowkey(P):return tuple(tuple(str(x) for x in y) for y in P)

# Partial-isometry support moments at base then on ALL tensor masks in size 4.
avg=[[[None]*2 for j in range(3)] for flag in range(2)]
for flag,ids in [(0,[0]),(1,list(range(1,7)))]:
    for mode in range(3):
        for role in range(2):
            t0=[[K(0),K(0)],[K(0),K(0)]]
            for i in ids:t0=add(t0,gp(equi[i][mode],role))
            avg[flag][mode][role]=t0
            assert t0==scale(II(2),K(F(len(ids),2)))

bank4=[];mom={}
for i,j in product(range(7),repeat=2):
    mask=(i>0,j>0)
    T0=tuple(kron(equi[i][k],equi[j][k]) for k in range(3))
    bank4.append(T0)
    for k,d in product(range(3),range(2)):
        tr0=gp(T0[k],d)
        assert tr0==kron(gp(equi[i][k],d),gp(equi[j][k],d))
        idx=mask+(k,d)
        if idx not in mom:mom[idx]=scale(II(4),K(0))
        mom[idx]=add(mom[idx],tr0)
for i,j,k,d in mom:
    n=(6 if i else 1)*(6 if j else 1)
    assert mom[i,j,k,d]==scale(II(4),K(F(n,4)))
    assert mom[i,j,k,d]==kron(avg[int(i)][k][d],avg[int(j)][k][d])
# Distinct product rays up to scalar and nonorthogonality at both physical index choices.
R=[[K(1),K(0)],[K(0),K(1)],[K(1),K(-1)]]
R=[[sum(a*b for a,b in zip(row,z)) for row in P] for z in R]
R4=[[x*y for x in a for y in b] for a,b in product(R,repeat=2)]
assert all(sum(x*y for x,y in zip(a,b))!=0 for a,b in product(R4,repeat=2))
assert len(R4)==9 # four of these are Kronecker products of an independent pair in R2

# A physical left shear E_{03} has operator-Schmidt rank >1; e00,e11 unchanged
# except e11 is sent to e11+e00 (rank-two as a 2-by-2 data matrix).
G=II(4);G[0][3]=K(1)
Gi=II(4);Gi[0][3]=K(-1)
assert mm(G,Gi)==II(4)
entangled=[(mm(G,A),B,mm(C,Gi)) for A,B,C in bank4]
def brent4(bank):
    Fz=[tuple([y for x in U for y in x] for U in tt) for tt in bank]
    for ab,bc,ca in product(range(16),repeat=3):
        q=sum(a[ab]*b[bc]*c[ca] for a,b,c in Fz)
        assert q==int(ab%4==bc//4 and bc%4==ca//4 and ca%4==ab//4)
brent4(entangled)
phi=lambda b:sum(sqF(A)*sqF(B)*sqF(C) for A,B,C in b)
p0=phi(bank4);p1=phi(entangled)
assert p0==F(40000,81)
assert p1.b==0 and p1.a>p0.a
report=dict(base_projector_groups=2,physical_axes=3,rank49_mask_projectors=len(mom),
            all_rank1_product_ray_checks=len(R4)**2,
            entangled_GL4_seed_check='I+E03 maps e11 to e11+e00, not a pure gauge',
            full_brent_equations=4096,
            exact_frobenius_phi_min=str(p0),entangled_shear_phi=str(p1))
Path('verify-D794-entangled-gauge-moment.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
