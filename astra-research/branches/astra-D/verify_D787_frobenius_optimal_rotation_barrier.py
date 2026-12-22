#!/usr/bin/env python3
"""Exact integer grid + global Lipschitz cover, all rotation choices of D786 minimizers."""
from fractions import Fraction as F
from pathlib import Path
import json

# Rebuild the three physical modes of the D786 P-gauge, no side effects past this line.
src=Path('audit_D786_strassen_sharp_schatten.py').read_text().split('# Break the equality',1)[0]
exec(src)
K0=10**6
SQLO=1732050; SQHI=1732051
assert SQLO**2<3*K0**2<SQHI**2
M=256
rot=[((M*M-i*i, -2*i*M),(2*i*M,M*M-i*i),M*M+i*i) for i in range(M+1)]
def compose(X,Y):return tuple(tuple(sum(s*t for s,t in zip(a,b)) for b in zip(*Y)) for a in X)
def fx(x):return int(x) if x.denominator==1 else (_ for _ in ()).throw(AssertionError(x))
def entries_scaled(Factor,k):
    return tuple(tuple(fx(6*(x.a if k==0 else x.b)) for x in row) for row in Factor)

reports=[]
for mode in range(3):
    mats=[[entries_scaled(tt[mode],k) for k in range(2)] for tt in equi]
    m=F(100)
    for u0,u1,da in rot:
        rotL=(u0,u1)
        left=[(compose(rotL,A),compose(rotL,B)) for A,B in mats]
        for v0,v1,db in rot:
            weight=[0]*4
            for i,(AA,BB) in enumerate(left):
                w=4 if i else 6 # weight 4/3 for rank ones, 2 for I
                for j in range(2):
                    (u,v),(x,y)=AA[j],BB[j]
                    for k,(z0,z1) in enumerate((v0,v1)):
                        # left nonsquare table still has just two rows; R_right^T => dot row with row.
                        A=u*z0+v*z1
                        B=x*z0+y*z1
                        weight[2*j+k]+=w*(abs(K0*A+SQLO*B)-abs(B))
            denom=18*K0*da*db
            mx=max(weight)
            assert mx*100>527*denom, (mode,mx/denom)
            m=min(m,F(mx,denom))
    reports.append(dict(mode=mode, all_grid_points=(M+1)**2, minimum_lower_at_grid=str(m),approximately=float(m)))
# t=tan(theta/2) is in [0,1] after reducing theta modulo pi/2 by signed row permutations.
# As a function of theta, for either coordinate derivative |∂| <= 2+16/sqrt(3)<12.
# Since |dtheta/dt|<=2 and each t is within 1/(2M) of a grid point,
# coordinate max can decrease at most 24/M from that point, including across zeros.
cert=F(527,100)-F(24,M)
assert cert>F('5.17')
report=dict(points_per_angle=M+1, coverage_of_all_physical_output_legs=reports,
            derivative_abs_bound_angular_per_variable=12,global_strict_lower=str(cert),
            approximate=float(cert),scope='Real orbit among global Frobenius minimizers only; no all-rank-seven global optimum.')
Path('verify-D787-frobenius-optimal-rotation-barrier.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
