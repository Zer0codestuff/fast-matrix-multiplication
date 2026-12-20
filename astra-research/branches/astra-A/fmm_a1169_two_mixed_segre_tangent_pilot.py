"""Exact mixed tangent spaces and genuine affine rank-one curves in the two exceptional residues."""
import itertools,json
from pathlib import Path
import numpy as np
import flint,sympy as sp
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'));Z=json.load(open('FMM-A1167-two-local-pure-family-saturation.json'))
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
rows=[]
for J in Z['fibres']:
    if J['bounded_exact_pure_families']:continue
    u,v=map(sp.Matrix,J['center']);d,e=u.rows,v.rows;p,q=J['pivots']
    N=sp.Matrix(G['annihilator'])
    # Displacements must preserve one fixed coordinate in each factor.
    U=sp.eye(d)[:,[j for j in range(d)if j!=p]];V=sp.eye(e)[:,[j for j in range(e)if j!=q]]
    A=N*(sp.kronecker_product(U,v)).row_join(sp.kronecker_product(u,V))
    K=st(A.nullspace(),A.cols);P=U*K[:U.cols,:];Q=V*K[U.cols:,:]
    r=K.cols;assert r<=J['full_tangent_dimension']
    x=sp.symbols('s:'+str(r));Y=sp.Matrix(x)
    S=N*sp.kronecker_product(P*Y,Q*Y)
    quads=[s for s in S if s]
    if not quads:r0=0;cand=[Y]
    else:
        coeff=sp.Poly(quads[0],x).monoms()
        mon=sorted(set(t for u0 in quads for t in sp.Poly(u0,x).monoms()))
        A0=sp.Matrix([[sp.Poly(u0,x).coeff_monomial(t)for t in mon]for u0 in quads]);r0=A0.rank()
        cand=[]
    lines=[]
    for i in range(r):
      for e0 in itertools.product((0,1,-1,2,-2),repeat=r-i-1):
        z=sp.Matrix([0]*i+[1]+list(e0));p0=P*z;q0=Q*z
        if not any(p0)or not any(q0):continue
        if any(N*sp.kronecker_product(p0,q0)):continue
        assert not any(N*(sp.kronecker_product(p0,v)+sp.kronecker_product(u,q0)))
        lines.append(dict(left=write(p0),right=write(q0)));break
    z=dict(residue=J['residue'],exact_tangent_dimension=r,mod2_dimension=J['full_tangent_dimension'],
           exact_pure_dimensions=J['pure_dimensions'],quadratic_form_rank=r0,verified_mixed_affine_curve_directions=lines,
           jacobian_null_basis=write(K))
    print({k:v for k,v in z.items()if k!='jacobian_null_basis'},flush=True);rows.append(z)
with Path('FMM-A1169-two-mixed-segre-tangent-pilot.json').open('x')as file:json.dump(rows,file,indent=2);file.write(chr(10))
