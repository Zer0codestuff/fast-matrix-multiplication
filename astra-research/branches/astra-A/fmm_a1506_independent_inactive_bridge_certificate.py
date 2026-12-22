"""Recompute the side-A free-leg clean-pin conditions from exact mixed commutator minors."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices

def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 U=[F for j in range(7)for F in M[j]];X=tensor(U);Z,d=compact(X);P=marginal_pivots(X);W=[sp.Matrix([int(i in (15,20)) for i in J])for J in P]
 H=json.loads(Path('FMM-A1504-one-free-leg-perturbation-ideal-result.json').read_text())[0]['ideals']
 clean=json.loads(Path('FMM-A1480-protected-rankone-slices-result.json').read_text())[0]['clean']
 branch=json.loads(Path('FMM-A1505-one-free-leg-clean-pins-result.json').read_text())
 assert len(H)==3 and all(B['closed']for B in branch if B['side']==0)
 Out=[];p=sp.symbols('p:7');V=sp.Matrix(p)
 for O in H:
    f=O['free'];g=(f+1)%3;a,b=(g+1)%3,(g+2)%3;A=matrices(Z,d,g);ref=sp.Matrix(list(map(sp.Rational,O['ref'])))
    assert not ref.dot(W[g])
    N=sum((v*M0 for v,M0 in zip(ref,A)),sp.zeros(7));assert N.det()
    B=V*W[b].T if a==f else W[a]*V.T
    Y=[(X+W[g][i]*B)*N.inv()for i,X in enumerate(A)]
    F=[]
    for R in O['cert']:
        E0=[sum((sp.Rational(v)*A for v,A in zip(W0,Y)),sp.zeros(7))for W0 in R['pair']]
        Q0=(E0[0]*E0[1]-E0[1]*E0[0]).applyfunc(sp.expand)
        p0=sp.Poly(Q0.extract(R['rows'],R['cols']).det(method='berkowitz'),*p,domain=sp.QQ).monic().as_expr()
        assert p0==sp.sympify(R['poly'])
        F.append(p0)
    G=sp.groebner(F,*p,domain=sp.QQ)
    C=next(C['vectors'][str(f)]for C in clean if C['h']==f)
    pin=sum(sp.Rational(v)*p[int(i)]for i,v in C.items())
    assert G.reduce(pin)[1]==0
    Y0=next(B for B in branch if B['side']==0 and B['free']==f)
    assert all(B['forced']for B in Y0['generic']) and Y0['closed']
    Out.append(dict(free=f,ref_det=str(N.det()),forcing_minors=len(F),forced_pin_functional=str(pin),branch=Y0['exception']))
    print(Out[-1],flush=True)
 with Path('FMM-A1506-independent-inactive-bridge-certificate-result.json').open('x')as file:json.dump(Out,file,indent=2)
if __name__=='__main__':main()
