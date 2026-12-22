#!/usr/bin/env python3
"""Rank of the full mixed obstruction at a pure supported orthogonal velocity."""
from pathlib import Path
src=Path('verify_D797_mixed_orthogonal_second_order_obstruction.py').read_text().split('delta=')[0]
exec(src)
from random import Random

# General outer edge controls with H_0,H_1,H_2 mod scalars, and pure inner skew direction.
Hs=[sp.Matrix([[1,0],[0,0]]),sp.Matrix([[0,1],[0,0]]),sp.Matrix([[0,0],[1,0]])]
def dd(e,t,H):
    n=(e+1)%3
    a=t[:e]+(list(-sp.Matrix(M(t[e]))*H),)+t[e+1:]
    b=t[:n]+(list(H*sp.Matrix(M(t[n]))),)+t[n+1:]
    return Wi*sp.Matrix([dc(a,z)+dc(b,z) for z in coord(2)])
U=[[[dd(b,T,Hb) for Hb in Hs] for T in B[1:]] for b in range(3)]
FQ=[(i,j) for i,j in product(range(64),repeat=2) if tags[i]&tags[j]==0]
p=65537
def to(x):
    x=sp.Rational(x)
    return (int(x.p)*pow(int(x.q),-1,p))%p
DU=[[[list(map(to,X)) for X in j] for j in i] for i in U]
DS=[list(map(to,X)) for X in Ds]
def mat(phi):
    G=[]
    for b,j,h in product(range(3),range(6),range(3)):
        u=[sum(phi[a][i]*DU[b][i][h][x]*DS[6*a+j][y]
               for a,i in product(range(3),range(6)))%p for x,y in FQ]
        G.append(u)
    return nmod_mat(list(map(list,zip(*G))),p)
R=Random(7991)
phi=[[R.randint(-3,3) for _ in range(6)] for _ in range(3)]
M0=mat(phi)
rank=M0.rank()
assert rank==54
report=dict(prime=p,positive_rank54_pure_phi=phi,
            resulting_obstruction_dimension=rank,domain_other_hierarchy=54,codomain=len(FQ),
            pure_branch_tangent_raw=197,full_center_raw=251,
            scope='Rank54 proves generic pure null curves confined locally to one known hierarchical branch, via real blow-up and analytic IFT. Not all pure directions or mixed ones.')
Path('verify-D799-pure-direction-blowup-rank.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
