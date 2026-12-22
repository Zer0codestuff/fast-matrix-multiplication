"""Identify the components of the half-frozen F481 gauge in native/concise supports."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from flint import fmpq as Qf,fmpq_mat as M
import sys
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),H)
def f(x):return Qf(x.numerator,x.denominator)
def sq(x):return Q(int(x.numerator),int(x.denominator))
def M0(X):return M([[f(x)for x in r]for r in X])
def flatten(A):return [z for r in A for z in r]
J0={0,1,4,7,8,10,11,13}
G=[[],[]]
for a,i in product(range(2),range(16)):
 G[int((i in J0)^(a==0))].append((a,i))
X=H['X'];t=(Q(-1),)*6
ps=[(Q(-1),Q(-1)),(Q(-1),Q(13)),(Q(13),Q(-1)),(Q(3),Q(4))]
for g in G:
 for a in range(2):
  print('mode',a,flush=True)
  W={}
  for b,i in g:
   if b!=a:continue
   n=X[i][a]
   if a==0:n=H['H']['tp'](n)
   Z,r=M0([n[j:j+4]for j in range(0,16,4)]).rref()
   k=tuple(tuple(sq(Z[j,k])for k in range(4))for j in range(r))
   W.setdefault(k,[]).append(i)
  for k,v in W.items():print(v,k,flush=True)
  R0=[]
  for b in ps:
   L,_=H['maps'](t[:2]+b+t[4:])
   V0=[]
   for k,v in W.items():
    R,r=M0(k).rref();JJ=[next(j for j in range(4)if R[i,j])for i in range(r)]
    CC=[j for j in range(4)if j not in JJ]
    Q0=[tuple(Q(int(l==j))-sum(Q(int(l==i))*sq(R[h,j])for h,i in enumerate(JJ))for l in range(4))for j in CC]
    U=[[sum(Q0[j][q]*L[a][4*q+s if a==0 else 4*s+q][h]for q in range(4))for h in range(8)]for j,s in product(range(2),range(4))]
    Z,r=M0(U).rref()
    V0.append(8-r)
   R0.append(V0)
  print('intersection dimensions at',ps,R0,flush=True)
