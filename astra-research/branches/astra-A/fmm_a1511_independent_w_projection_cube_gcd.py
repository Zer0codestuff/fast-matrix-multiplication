"""Recompute the two relatively prime commutator minors of each W-quotient side."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices
from fmm_a1503_independent_two_boundary_lines_certificate import minor
t=sp.Symbol("t")
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());Z=json.loads(Path('FMM-A1509-w-quotient-mixed-commutator-rank9-result.json').read_text());R=[]
 N=sp.Matrix([[int(i in (15,20))for i in range(36)]]).nullspace()
 for side,I in enumerate((range(7),range(7,14))):
    X={p:sp.Rational(v)for p,v in tensor(F for j in I for F in M[j]).items()}
    for h in range(3):X=project(X,h,N)
    X={p:Q(v)for p,v in X.items()};P=marginal_pivots(X);Y,d=compact(X)
    u=[{int(j):sp.Rational(v)for j,v in W.items()}for W in E[side]['part']]
    W=[sp.Matrix([sum(v*N[i][j]for j,v in u[h].items())for i in P[h]])for h in range(3)]
    F=[]
    for O in Z[side]['cert']:
        h=O['axis'];a,b=(h+1)%3,(h+2)%3;A=matrices(Y,d,h);X1=[V+t*W[h][i]*W[a]*W[b].T for i,V in enumerate(A)]
        for p in O['minor_certificates']:
            V=sum((x*M0 for x,M0 in zip(p['ref'],X1)),sp.zeros(6));r=sp.Rational(p['ref_det']);assert V.subs(t,0).det()==r
            N0=V.adjugate(method='berkowitz')/r
            C=[sum((sp.Rational(x)*M0 for x,M0 in zip(q,X1)),sp.zeros(6))for q in p['pair']]
            X0=(C[0]*N0*C[1]-C[1]*N0*C[0]).applyfunc(sp.expand)
            f=minor(X0,p['rows'],p['cols']);assert f==sp.sympify(p['minor'])
            F.append(sp.Poly(f,t,domain=sp.QQ))
    assert len(F)>=2
    g=F[0]
    for f in F[1:]:g=sp.gcd(g,f)
    assert g.degree()==0
    R.append(dict(side=side,degree=[f.degree()for f in F],exact_gcd=str(g.monic().as_expr()),rank_lower=9))
    print(R[-1],flush=True)
 with Path('FMM-A1511-independent-w-projection-cube-gcd-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
