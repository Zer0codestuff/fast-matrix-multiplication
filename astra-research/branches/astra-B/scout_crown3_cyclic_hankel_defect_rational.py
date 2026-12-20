"""Finite two-parameter rational cyclic-vector family for one mixed-pair defect."""
from itertools import product
from fractions import Fraction as F
from math import gcd,isqrt
from pathlib import Path
import json,time,sys
from sympy import symbols,Poly,QQ
from scout_crown3_cyclic_hankel_defect_param import p,t,u,D,G,F as mul,L,compact

def run(P,H):
    T=sorted(set(F(a,b)for b in range(1,H+1)for a in range(-2*H,2*H+1)if gcd(a,b)==1 and a),key=lambda q:(max(abs(q.numerator),q.denominator),abs(q),q))
    X=Poly(compact([1,u]),u);Y=X.as_expr()/(-16*p*t*(D*u*u-1))
    Y=Poly(Y.cancel(),u);assert Y.degree()==2
    R=[];tt=time.monotonic()
    for P0 in range(1,P+1):
        D0=(P0-1)*(P0+3)
        A=[Poly(z.subs(p,P0),t,domain=QQ)for z in Y.all_coeffs()]
        R0=[]
        for t0 in T:
            if D0*t0*t0==1:continue # nonprimitive theta in this family
            a,b,c=(F(v(t0))for v in A)
            if not a:
                S=[-c/b]if b else []
            else:
                q=b*b-4*a*c
                if q<0:continue
                g,h=isqrt(q.numerator),isqrt(q.denominator)
                if g*g!=q.numerator or h*h!=q.denominator:continue
                S=[(-b+e*F(g,h))/(2*a)for e in (-1,1)]
            for u0 in S:
                if D0*u0*u0==1:continue
                R0.append((str(t0),str(u0)))
                break
            if R0:break
        R.append(dict(p=P0,solutions=R0,tested=len(T),scope='theta=alpha(1+t beta), cyclic scalar data 1+u beta; exact rational quadratic roots in u, finite t shortlist'))
        print(R[-1],time.monotonic()-tt,flush=True)
    Path(f'B-E35-CROWN3-CYCLIC-HANKEL-DEFECT-RATIONAL-p{P}-d{H}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
