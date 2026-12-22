"""Find necessary stable lattices of the actual boundary-scalar contraction orders."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
from math import lcm,prod
from hashlib import sha256
from collections import Counter
import json
from sympy import Matrix, Rational
from sympy.matrices.normalforms import hermite_normal_form
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
def at(t,v):
 e,L=v
 return sum(c*prod(t[i]**j for i,j in enumerate(g))for g,c in L)/prod(x**j for x,j in zip([q for u in t for q in (u,u-1)],e))
def sym(x):return Rational(x.numerator,x.denominator)
def v2(v):
 if not v:return 10000
 a,b=abs(int(v.p)),int(v.q)
 return (a&-a).bit_length()-(b&-b).bit_length()
def trace(x):return sum(x[i,i]for i in range(4))
def enc(A):return [str(x)for x in A]
I=Matrix.eye(4)
Y=[]
for state in ('002','102','200','201','202','222'):
 t=tuple((Q(2),Q(-1),Q(1,2))[int(x)]for x in state)
 A=[[Matrix(4,4,[sym(at(t,v))for v in a])for a in s]for s in D]
 L=[];certs=[]
 for a in range(3):
  B=[s[a]*s[(a+1)%3]*s[(a+2)%3]for s in A]
  W=[]
  for i,q in enumerate(B):
   for j,r in enumerate(B[:i+1]):
    v=trace(q*r)
    if v2(v)<0:W.append((v2(v),i,j,str(v)))
  if W:print(state,a,'negative order trace witness',min(W),flush=True);certs.append(dict(a=a,tr=min(W)));L.append(None);continue
  C=I;cuts=[]
  for j in range(18):
   U=Matrix.hstack(C,*(q*C for q in B))
   den=lcm(*(int(x.q)for x in U))
   assert den&(den-1)==0
   F=hermite_normal_form(U*den)/den
   delta=v2(F.det())
   cuts.append(delta)
   if F==C:break
   C=F
  stable=F==C and len(cuts)<18
  if stable:print(state,a,'stable',cuts,enc(C),flush=True);L.append(C)
  else:print(state,a,'growth',cuts,flush=True);L.append(None)
  certs.append(dict(a=a,indices=cuts,basis=enc(C)if stable else None))
 if all(q is not None for q in L):
  G=[q.inv()for q in L]
  X=[[G[a]*s[a]*L[(a+1)%3]for a in range(3)]for s in A]
  d=[sum(min(v2(u)for u in t)for t in s)for s in X]
  print(state,'gauge valuations',Counter(d),flush=True)
  certs.append(dict(whole_atom_valuation=d))
 Y.append(dict(state=state,t=list(map(str,t)),certs=certs))
(p/'scout_F459_boundary_stable_lattices.json').write_text(json.dumps(Y,indent=2)+'\n')
