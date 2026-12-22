"""Probe the unpunctured D948/D956 six-parameter tori near exceptional coordinates."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import json,re
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
H=globals().copy();H['__file__']=str(p.parent/'f432-replay'/'scout_F433_rational_slope_family.py')
exec(compile(Path(H['__file__']).read_text().split('grid=(1,-1,3)')[0],H['__file__'],'exec'),H)
M=H['H'];J=M['J'];U=M['U'];q=J['binary_slot_factors'];solver=M['solve_system']
W=H['X']
D=json.loads((P/'verify-D948-DPS48-explicit-palette-torus.json').read_text())['per_vertex']
E=json.loads((P/'verify-D956-DPS48-exterior-exceptional-divisor.json').read_text())['axes']
N=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
def poly(s,x,y):
 z=Q(0)
 for t in (s.replace(' ','').replace('-', '+-')).split('+'):
  if not t:continue
  if t in ('-1','1','0'):z+=Q(t);continue
  sg=-1 if t.startswith('-')else 1
  t=t.lstrip('-')
  b=Q(sg)
  for v in t.split('*'):
   if v=='x':b*=x
   elif v=='y':b*=y
   elif v.startswith('x^'):b*=x**int(v[2:])
   elif v.startswith('y^'):b*=y**int(v[2:])
   else:b*=Q(v)
  z+=b
 return z
def mat(A,B):
 return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def tp(A):return [A[4*j+i]for i,j in product(range(4),repeat=2)]
def get(a,t,r):
 if not t:return [[H['poly'](c,r)/H['poly'](s['den'],r) for c in s['num']]for s in W[a]]
 a0=E[a];x=1+t;y=1+r*t
 B=sum(a0['gauge_right_idempotent'],[])
 G=[t*(i%5==0)+(1-t)*b for i,b in enumerate(B)]
 H0=[(i%5==0)+(t-1)*b for i,b in enumerate(B)]
 L=[]
 for s in D[a]['slot_projectors']:
  z=poly(s['trace_denominator'],x,y)
  A=[poly(f,x,y)/z for f in s['outer_numerator']]
  if a0['transpose_for_sparse']:A=tp(A)
  P=mat(mat(G,A),H0);P=[w/t for w in P]
  if a0['transpose_for_sparse']:P=tp(P)
  assert sum(P[i]for i in range(0,16,5))==1 and all(v.denominator%2 for v in P)
  L.append(P)
 return L
def res(t,r,axes):
 A,B,C=[get(a,t[a],r[a])for a in range(3)]
 R=[]
 for u,v,w in product(*axes):
  i,l=divmod(u,4);j,n=divmod(v,4);k,m=divmod(w,4)
  R.append(int((u,v,w)in N)-sum(a[4*i+m]*b[4*j+l]*c[4*k+n]for a,b,c in zip(A,B,C)))
 return R
if __name__=='__main__':
 Y=[]
 for t,r in [(t,(1,1,1))for t in product((0,2,-2),repeat=3)]+[((2,2,2),(1,-1,1)),((2,2,2),(3,3,3)),((-2,2,-2),(3,1,-1))]:
  T=res(t,r,U)
  F=solver(q,T,stop=96)
  print(t,r,{a:v for a,v in F.items()if a!='slots'},flush=True)
  Y.append(dict(diagonal=t,slopes=r,solution=F))
 (p/'scout_F435_nondegenerate_core17.json').write_text(json.dumps(Y,indent=2,default=str)+'\n')
