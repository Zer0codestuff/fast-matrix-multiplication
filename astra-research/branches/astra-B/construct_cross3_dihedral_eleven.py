"""Exact dihedral 6+3+2 chart and rational gluing test for the weighted 6-cycle."""
from pathlib import Path
from fractions import Fraction as Fq
from sympy import symbols,Poly,solve,factor
from flint import fmpq
import json
from scout_cross3_dihedral_waring import S,T,A,B,C,D,p,z,orb,F,V0

def chart():
    z=6*p/(p+3)**2
    P={A:(2*p*z+54*p+3*z+96)/432,B:(5*p*z+12*z+24)/432,C:1,D:1/(p+2)}
    a,b,c,q=symbols('a b c q');u=2*(P[A]-P[B]);v=2*(P[A]+2*P[B])/3
    Q={a:factor(2*(p+8)/9-q*6*v**3),b:factor(2*(p+2)-q*6*v*u**2),c:factor(2*(p-1)-q*2*u**3)}
    k=factor(Q[b]/(3*Q[c]))
    delta=factor(Q[a]-3*Q[c]*k**3)
    J=dict(row={str(x):str(factor(v))for x,v in P.items()},pure={str(x):str(factor(v))for x,v in Q.items()},orbit3_radius=str(k),pure_leftover=str(delta),parity_cross=str(z),square_test=str(factor(3*delta/z)),numerator=str(factor((9*Q[a]*Q[c]**2-Q[b]**3)/(3*z))))
    print(J,flush=True)
    Path('B-E35-CROSS3-DIHEDRAL-ELEVEN-CHART.json').write_text(json.dumps(J,indent=2)+'\n')
    return P,Q,k,delta,z
if __name__=='__main__':chart()
