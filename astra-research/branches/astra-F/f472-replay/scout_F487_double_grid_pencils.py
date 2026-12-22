"""Binary determinant slice pencils associated to the two half-frozen colour grids."""
from pathlib import Path
p=Path(__file__).parent
P=p/'scout_F486_double_grid_recovery.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('for g,A in enumerate(map(frozen,groups)):')[0],str(P),'exec'),H)
from math import isqrt,prod
from fractions import Fraction as Q
import json
def det(v):return v[0]*v[3]-v[1]*v[2]
def discr(M):
 A,B=M;a=det(A);c=det(B)
 b=A[0]*B[3]+A[3]*B[0]-A[1]*B[2]-A[2]*B[1]
 return b*b-4*a*c
def root(q):
 n,d=q.numerator,q.denominator
 if n<0:return None
 u,v=isqrt(n),isqrt(d)
 return Q(u,v)if u*u==n and v*v==d else None
def sqfree(q):
 if not q:return 'zero'
 from flint import fmpz
 s=abs(q.numerator)*q.denominator
 return (-1 if q<0 else 1)*prod(int(p)for p,k in fmpz(s).factor()if k%2)
def out(t,A):
 v=H['flagsrun'](t,A);R,C0,H0,K=v
 S=[[[[H['sq'](K[k][2*a+j,2*b+l])for j,l in H['product'](range(2),repeat=2)]for k in range(8)]for b in range(4)]for a in range(4)]
 S=[[H['basis'](X)for X in r]for r in S]
 return [[sqfree(discr(X))for X in r]for r in S],S
J=[]
for gi,A in enumerate(map(H['frozen'],H['groups'])):
 for x,y in [(-1,-1),(-1,13),(13,-1),(-1,-64),(-1,-15),(-1,201),(3,4),(2,3),(3,2),(-2,-2),(14,27),(-2,Q(-1,2))]:
  t=H['t0'][:2]+tuple(map(Q,(x,y)))+H['t0'][4:]
  E,X=out(t,A)
  R0=dict(group=gi,x=str(x),y=str(y),discriminant_squarecases=E);J.append(R0)
  print(R0,flush=True)
(p/'scout_F487_double_grid_pencils.json').write_text(json.dumps(J,indent=2)+'\n')
