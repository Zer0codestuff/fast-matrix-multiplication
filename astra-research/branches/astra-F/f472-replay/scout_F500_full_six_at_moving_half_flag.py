"""Probe the exact middle-flag chart with independent movement at both outer vertices."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
from flint import fmpq as Qf,fmpq_mat as M
import sys,json
p=Path(__file__).parent
P=p/'scout_F484_middle_same_colour_flag_hensel.py'
A=globals().copy();A['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nif len(sys.argv)>4')[0],str(P),'exec'),A)
P=p/'scout_F477_rank16_natural_D887_gauge_sixth_parameter.py'
B=globals().copy();B['__file__']=str(P);exec(compile(P.read_text().split('O=[]')[0],str(P),'exec'),B)
H=A['H'];J=A['J'];p0=A['p0'];mod=A['mod'];X0=A['T']
def fm(X):return M([[Qf(v.numerator,v.denominator)for v in z]for z in X])
def sq(x):return Q(int(x.numerator),int(x.denominator))
def M0(X):return M([[Qf(q.numerator,q.denominator)for q in row]for row in X])
def rows(a,i,V):
 n=V[i][a];w=X0[i][a]
 if a==0:n=H['H']['tp'](n);w=H['H']['tp'](w)
 v=[n[k:k+4]for k in range(0,16,4)];w=[w[k:k+4]for k in range(0,16,4)]
 S=[tuple(c)for c in combinations(range(4),2)]
 I,J=next((i,j)for i,j in product(S,S)if mod(w[i[0]][j[0]]*w[i[1]][j[1]]-w[i[0]][j[1]]*w[i[1]][j[0]]))
 F=M0([[v[i][j]for j in J]for i in I]).inv()*M0([v[i]for i in I])
 U=[]
 for j in range(4):
  if j in J:continue
  q=[Q(int(r==j))for r in range(4)]
  for i,k in enumerate(J):q[k]=-sq(F[i,j])
  assert all(not sum(a*b for a,b in zip(w,q))for w in v)
  U.append(q)
 if a==0:N=[[int(k1==j0)*v[k0]for k0,k1 in product(range(4),repeat=2)]for v in U for j0 in range(4)]
 else:N=[[int(k0==j0)*v[k1]for k0,k1 in product(range(4),repeat=2)]for v in U for j0 in range(4)]
 return N
N=[]
for j,theta in enumerate([(1,0,0,1,0,0),(0,1,0,1,0,0),(0,0,0,1,1,0),(0,0,0,1,0,1),(1,1,1,2,1,1),(1,2,3,4,5,6)]):
 if len(sys.argv)>3 and j!=int(sys.argv[3]):continue
 t=tuple(Q(-1+2*p0*u)for u in theta)
 ref=B['frame'](t);q0=tuple(t[:3])+(1/t[2],)+tuple(t[4:]);L,_=H['maps'](q0)
 V=H['native'](ref,L)
 group=[((a,i),rows(a,i,V))for (a,i),W in A['G'][0]]
 # Match the same slot/flag; A.scout's ambient derivative uses the moving plane reduced mod prime.
 Z=A['scout'](t,group)
 print(theta,{k:v for k,v in Z.items()if k not in ('raw','modulus','slots')},flush=True)
 N.append(dict(theta=theta,t=t,result=Z))
suffix='_'+sys.argv[3] if len(sys.argv)>3 else ''
(p/f'scout_F500_full_six_moving_half_flag_p{p0}_d{A["depth"]}{suffix}.json').write_text(json.dumps(N,default=str,indent=2)+'\n')
