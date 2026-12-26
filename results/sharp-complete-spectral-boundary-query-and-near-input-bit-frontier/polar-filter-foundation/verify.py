from fractions import Fraction as F
from math import comb
import json

counts = dict(pole=0, endpoint=0, segment=0, bank=0)
# Test exact truncated positive pole shift on the positive ray, with analytic
# crude tail majorant used in the proof. Complex sector test uses the same
# triangle majorant via |r/(z+b)|<=1/a.
for rho in [F(1,8), F(1,20), F(1,100)]:
    for b in [F(0),F(1,2),F(4),F(9)]:
        r=rho+b; u=F(1,64); v=u/(1+u); bn=b+u*r; rn=r*(1+u)
        for m in range(1,9):
            for z in [rho, F(1,3), F(1)]:
                for L in [2,8,24]:
                    cs=[(1-v)**m*comb(m+j-1,j)*v**j for j in range(L)]
                    assert sum(cs)<=1
                    P=sum(c*(rn/(z+bn))**(m+j) for j,c in enumerate(cs))
                    B=4**m*(4*v)**L/(1-4*v)
                    assert 0<=(r/(z+b))**m-P<=B
                    counts["pole"]+=1
# Exact far-sector geometry via horizontal projection x <= d and slope tan.
# For every d and x, endpoint bound holds over the ray segment.
for c1 in [F(1),F(3,2),F(7,4),F(15,8),F(31,16)]:
    t=c1/2
    for slope in [F(0),F(1,128),-F(1,128),F(1,32),-F(1,32)]:
        cap=t*t+c1*c1*slope*slope
        assert cap<1
        for d in [c1*F(k,16) for k in range(17)]:
            assert (d-t)**2+d*d*slope*slope<=cap
            counts["endpoint"]+=1
            for x in [d*F(k,16) for k in range(17)]:
                assert (x-t)**2+x*x*slope*slope<=cap
                counts["segment"]+=1
# Actual shared matvec bank reproduces direct polynomial evaluation,
# including nonnormal triangular similarities with coalescent labels.
def mv(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def add(x,y): return [a+b for a,b in zip(x,y)]
def scale(a,x): return [a*b for b in x]
for lo in [F(0),F(1,4),F(7,8),F(1)]:
    for shear in [F(0),F(1,16),F(-1,4),F(3,2)]:
        A=[[F(1),shear*(lo-1)],[F(0),lo]]
        g=[F(2,3),F(-7,10)]
        powers=[g]
        for j in range(8): powers.append(mv(A,powers[-1]))
        for w in [F(1),F(15,16),F(7,8)]:
            co=[F((-1)**j, j+1) for j in range(9)]
            direct=[F(0),F(0)]
            for a in reversed(co):
                direct=add(scale(-F(1,3),add(mv(A,direct),scale(-w,direct))),scale(a,g))
            transformed=[sum(co[j]*(-F(1,3))**j*comb(j,k)*(-w)**(j-k) for j in range(k,9)) for k in range(9)]
            bybank=[F(0),F(0)]
            for a,p in zip(transformed,powers):bybank=add(bybank,scale(a,p))
            assert direct==bybank
            counts["bank"]+=2
print(json.dumps(counts,sort_keys=True))
