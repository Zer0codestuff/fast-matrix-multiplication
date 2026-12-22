"""Global order at the matched integral palette base, and physical intertwiners to D1069."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
import json
from flint import fmpq,fmpq_mat
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors'][:32]
F=json.loads((p/'verify_F463_D948_integral_exterior_gauges.json').read_text())
def mm(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def at(v):
 e,L=v
 return fmpq(sum(c*(-1)**sum(g)for g,c in L),prod(x**n for x,n in zip((-1,-2,-1,-2,-1,-2),e)))
def qbase(a):
 r,E=a['num'],a['exponents']
 return fmpq(sum(v*(-2)**g[0]for g,v in r),(-1)**(E[0]+E[1]))
def kernel(A,n):
 R,r=fmpq_mat(A).rref();W=[next(j for j in range(n)if R[i,j])for i in range(r)];C=[]
 for i in range(n):
  if i in W:continue
  X=[fmpq(0)]*n;X[i]=fmpq(1)
  for j,k in enumerate(W):X[k]=-R[j,i]
  C.append(X)
 return C
N=[[[at(v)for v in a]for a in s]for s in D]
Y=[]
for a,f in enumerate(F):
 P0=[[qbase(x)for x in q]for q in f['projectors']]
 P1=[mm(mm(s[a],s[(a+1)%3]),s[(a+2)%3])for s in N]
 W=f['residue_generating_words'];J=[]
 for w in W:
  h=[fmpq(int(i%5==0))for i in range(16)]
  for i in w:h=mm(h,P0[i])
  J.append(h)
 det=fmpq_mat(J).det()
 assert abs(det)==1 and P0==P1 and all(v.denominator==1 for A in P0 for v in A)
 def yy(A,B):
  return [[(A[4*k+j]if r==i else 0)-(B[4*i+r]if k==j else 0)for r,k in product(range(4),repeat=2)]for i,j in product(range(4),repeat=2)]
 Q0=kernel([v for U,V in zip(P1,P0)for v in yy(U,V)],16)
 print('vertex',a,'32 literal native projectors agree; word determinant',str(det),'intertwiner dimension',len(Q0),flush=True)
 if Q0:
  for q in Q0:print('intertwiner',list(map(str,q)),fmpq_mat([q[4*i:4*i+4]for i in range(4)]).det(),flush=True)
 Y.append(dict(a=a,word_det=str(det),intertwiners=[list(map(str,q))for q in Q0]))
(p/'scout_F464_D948_integer_canonical_base.json').write_text(json.dumps(Y,indent=2)+'\n')
