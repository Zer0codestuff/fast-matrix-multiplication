"""Uniform residual certificate for A/C both row-half-colour balanced."""
from itertools import product,combinations
from pathlib import Path
from sympy import Matrix
from replay_E35_Cstar_nonlocal_bulk_physical import dual_sides,DUAL_SAME
from certify_E35_Cstar_nonlocal_bulk import Q
import json
K=tuple(product(range(2),range(4),range(2)))
def colour(i,k):
    return {k%2:1 if k<2 else -1}if i!=1 else {k:1}
def vec(j,k,d):
    L=[{}, {}, {}];L[j],L[(j+1)%3],L[(j+2)%3]=*dual_sides(j,k),colour((j+2)%3,d)
    return Matrix([L[0].get(i,0)*L[1].get(h,0)*L[2].get(c,0)for i,h,c in K])
def run():
    want=Matrix.zeros(16,1)
    for (j,k,c),v in Q['same_edge_representation']['coefficients']:
        want+=int(v)*vec(j,k,c)
    HAVE={}
    for j,k in product(range(3),range(6)):
        v=tuple(sum((O[k][c]*vec(j,k,c)for c in range(4)),Matrix.zeros(16,1))for O in Q['two_rebate_output_matrices'])
        if any(any(Z)for Z in v):HAVE[j,k]=v
    assert tuple(HAVE)==((0,0),(0,1),(0,3),(0,4),(2,2),(2,5))
    assert all((j,k)in HAVE for j,k,c in DUAL_SAME)
    S=sum((w*vec(*j) for j,w in DUAL_SAME.items()),Matrix.zeros(16,1));assert S==want
    A=Matrix.hstack(*(vec(j,k,c)for j,k in HAVE for c in range(4 if (j+2)%3==1 else 2)))
    from E35_triangle_star_weaker_symbolic_pairs import val,lin
    V=(0,1,2);T=[('cube',V,b)for b in (0,1)]+[('tri',V[i:]+V[:i],b)for i in range(3)for b in (0,1)]
    U=[tuple(val(m,t,k) for k,m in enumerate(('00','free','00')))for t in T]
    U=[(A0,lin((-1,B))if t[0]=='cube' and t[2] else B,C)for t,(A0,B,C) in zip(T,U)]
    def mat(W,a,b):
        V=[{(i,j):s*t for (i,s),(j,t)in product(U[a].items(),U[b].items())}for U in W]
        K0=sorted(set.union(*(set(U)for U in V)));return Matrix([[U.get(k,0)for U in V]for k in K0])
    R0=tuple(mat(U,a,b).rank()for a,b in combinations(range(3),2));assert R0==(8,7,8)
    q=mat(U,0,2).nullspace()[0];after=[]
    for p,r in enumerate(q):
        if not r:continue
        X=[(A0,lin((1,B),(-int(q[j]/r),U[p][1])),C)for j,(A0,B,C)in enumerate(U)if j!=p]
        Q0=tuple(mat(X,a,b).rank()for a,b in combinations(range(3),2));assert Q0==(7,7,7);after.append(Q0)
    J=dict(repeat_survivor_templates=list(HAVE),same_edge_coefficients=list(DUAL_SAME.items()),same_edge_rows=16,same_edge_span=A.rank(),new_terms_per_arc=4,edge_recipients=(0,8),raw_angular_pair_ranks=R0,local_pivots_scoped_ranks=after,scope='one orientation, actual half-colour linear image; exact linear span certificate, not a local tensor-rank lower bound')
    Path('B-E35-CSTAR-DUAL-HALF-COLOUR-NONLOCAL-EXACT.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run()
