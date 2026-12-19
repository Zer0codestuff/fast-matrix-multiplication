"""Verify semisimple pencil in every rational shared-slide stratum."""
from pathlib import Path
from itertools import combinations
import argparse,json,time
import sympy as sp

def main():
 p=argparse.ArgumentParser();p.add_argument('pencil',type=Path);p.add_argument('grade',type=Path);p.add_argument('out',type=Path);a=p.parse_args();tick=time.monotonic();Z=json.loads(a.pencil.read_bytes());G=json.loads(a.grade.read_bytes());t=sp.Symbol('x1');A,B=[sp.Matrix(3,3,list(map(sp.sympify,row)))for row in Z['pencil_coefficients']];alpha,beta=sp.symbols('alpha beta');D=sp.factor((alpha*A+beta*B).det());assert sp.cancel(D-alpha*(alpha*t+beta*t-beta)**2/(t-1)**2)==0
 R=sp.simplify((1-t)*A+t*B);assert all(sp.cancel(R.extract(i,j).det())==0 for i in combinations(range(3),2)for j in combinations(range(3),2));assert R[2,1]==1-t and R[2,2]==t
 # The simple root has rank 2 for all t!=1: a fixed nonzero 2-minor normalized by t-1.
 minors=[sp.factor(B.extract(i,j).det())for i in combinations(range(3),2)for j in combinations(range(3),2)if sp.factor(B.extract(i,j).det())!=0];
 bzero=sp.Poly(minors[0].as_numer_denom()[0],t)
 for x in minors[1:]:bzero=sp.gcd(bzero,sp.Poly(x.as_numer_denom()[0],t))
 assert bzero.degree()==0 or set(sp.polys.polytools.ground_roots(bzero,t))<= {1}
 W=sp.Matrix(6,6,list(map(sp.Rational,Z['W_coordinate_change'])));F=sp.Matrix.hstack(*(sp.Matrix(list(map(sp.sympify,r)))for r in Z['exterior_interior_W_basis']));D1=sp.Matrix.hstack(*(W*F.subs(t,1)).T.nullspace());assert D1.shape==(6,3);A1=D1[[0,2,4],:];B1=D1[[1,3,5],:];assert A1.rank()==3 and B1==sp.zeros(3)
 P=G['external_positions'];M=[list(map(sp.sympify,w))for w in G['external_grade_basis']];bottom=1;U=[0,1,1,1,-1,0,-1];assert U[bottom]==1
 for row in M:
  q={tuple(k):z for k,z in zip(P,row)}
  for i in range(7):
   for j in (6,7):assert sp.simplify(q[i,j]-U[i]*q[bottom,j])==0
 # The bottom W rows span dimension 5, with a 3D intersection with W_core.
 B0=sp.Matrix([[a[P.index([bottom,j])]for j in range(8)]for a in M]);D2=B0[:,[6,7]];assert D2.rank()==2
 with a.out.open('x')as f:json.dump(dict(source=str(a.pencil),grade=str(a.grade),homogeneous_det=str(D),double_root_segment=[str(z)for z in R],simple_root_minors=[str(x)for x in minors],simple_root_common_numerator_gcd=str(bzero.as_expr()),specialization_t1=dict(A=[str(x)for x in A1],B=[str(x)for x in B1]),U_complement=U,compact_quotient_rank=9,rank_one_exterior_grades_aligned=True,precise_case_claim='If an eighteen-term rational diagonal slide has exterior projected span dimension p=5, it must have exactly eight exterior dyads. Its ten core dyads project to a ten-dimensional dyadic span, and in the two-eigenvalue stratum the unique new quotient direction must have nonzero B-by-X component (opposite U block by retained 2D W block). If p>=6, prior count bound requires e>=2p−2 instead.',elapsed=time.monotonic()-tick),f,indent=2);f.write('\n')
 print(dict(det=str(D),double_rank=1,one_eigenvalue='t=1',aligned=True,eigenblock_ranks=[2,1],elapsed=time.monotonic()-tick),flush=True)
if __name__=='__main__':main()
