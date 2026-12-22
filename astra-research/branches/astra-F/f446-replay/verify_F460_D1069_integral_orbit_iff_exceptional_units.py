"""Standard-library eight polynomial identities for the exact D1069 scalar-orbit obstruction."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors'];assert len(D)==48
def add(*a):
 z={}
 for R in a:
  for k,v in R.items():z[k]=z.get(k,0)+v
 return {k:v for k,v in z.items()if v}
def mul(a,b):
 z={}
 for i,v in a.items():
  for j,w in b.items():
   k=tuple(x+y for x,y in zip(i,j));z[k]=z.get(k,0)+v*w
 return {k:v for k,v in z.items()if v}
I={(0,0,0):1}
V=[{tuple(int(i==j)for i in range(3)):1}for j in range(3)]
W=[z for t in V for z in (t,add(t,{(0,0,0):-1}))]
def mm(A,B):return [add(*(mul(A[4*i+k],B[4*k+j])for k in range(4)))for i,j in product(range(4),repeat=2)]
def tr(A):return add(*(A[i]for i in range(0,16,5)))
def pm(M):return {tuple(int(x)for x in k):int(v)for k,v in M if v}
X=[[[pm(L)for d,L in a]for a in s]for s in D]
E=[]
for s in D:
 assert all(len({tuple(d)for d,L in a})==1 for a in s)
 E.append([sum(a[0][0][k]for a in s)for k in range(6)])
def cycles(j,s):
 return mm(mm(X[s][j],X[s][(j+1)%3]),X[s][(j+2)%3])
def term(r):
 sign=r.startswith('-');q=r[1:]if sign else r
 a=I if q=='1'else V[int(q[1])]
 return {k:-v for k,v in a.items()}if sign else a
Y0=[
 (0,7,2,'t0',None),
 (0,9,0,'-1',0),
 (0,32,4,'t0',1),
 (1,4,2,'-t1',None),
 (1,14,3,'1',2),
 (2,5,1,'-t2',None),
 (2,6,0,'-1',4),
 (2,32,2,'-1',5),
]
R=[]
for a,r,s,b,c in Y0:
 z=tr(mm(cycles(a,r),cycles(a,s)))
 y=term(b);e=[x+w for x,w in zip(E[r],E[s])]
 for u,h in zip(W,e):
  for _ in range(h):y=mul(y,u)
 if c is not None:z=mul(z,W[c])
 assert z==y,(a,r,s,b,c)
 R.append(dict(vertex=a,slots=[r,s],numerator=b,denominator=c,cleared_coefficients=len(y)))
 print(a,r,s,b, ' / '+str(['t0','t0−1','t1','t1−1','t2','t2−1'][c])if c is not None else '')
(p/'verify_F460_D1069_integral_orbit_iff_exceptional_units.json').write_text(json.dumps(R,indent=2)+'\n')
