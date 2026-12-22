"""Universal physical gauge pole lower via 32 exterior projector orders."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import gcd,prod
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
def at1(v):
 den,L=v
 return sum(c for _,c in L)
def mat(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def br(A,B):
 r=0
 for i,j in product(range(4),repeat=2):r|=(sum(((A>>(4*i+k))&1)*((B>>(4*k+j))&1)for k in range(4))&1)<<(4*i+j)
 return r
def det(A):
 A=[list(map(Q,x))for x in A];n=len(A);z=Q(1)
 for j in range(n):
  i=next((k for k in range(j,n)if A[k][j]),None)
  if i is None:return 0
  if i!=j:A[i],A[j]=A[j],A[i];z=-z
  x=A[j][j];z*=x
  for k in range(j+1,n):
   f=A[k][j]/x
   if f:A[k]=[u-f*v for u,v in zip(A[k],A[j])]
 assert z.denominator==1
 return z.numerator
E=[[[at1(v)for v in a]for a in s]for s in D[:32]]
assert all(d[1]==d[3]==d[5]==0 for s in D[:32]for a in s for d,_ in a)
I=[int(i%5==0)for i in range(16)]
Y=[]
for a in range(3):
 G=[mat(mat(s[a],s[(a+1)%3]),s[(a+2)%3])for s in E]
 Z=[sum((v%2)<<i for i,v in enumerate(x))for x in G]
 B=[];span={0};H=[]
 def add(w,x,z):
  if z not in span:
   B.append((w,x,z));span.update(x^z for x in list(span))
 add((),I,0x8421)
 for j,X in enumerate(Z):add((j,),G[j],X)
 for w,x,z in B:
  if len(B)==16:break
  for j,X in enumerate(Z):
   X0=br(z,X)
   if X0 not in span:add(w+(j,),mat(x,G[j]),X0)
 assert len(B)==16==len(span).bit_length()-1
 v=det([x for _,x,_ in B])
 print('vertex',a,'det integer witness',v,'max word length',max(map(lambda z:len(z[0]),B)),flush=True)
 M0=[x for _,x,_ in B];assert abs(v)==1
 annihilator=[((-1)**(15+j))*det([[u for k,u in enumerate(x)if k!=j]for x in M0[:15]])//v for j in range(16)]
 assert [sum(a*b for a,b in zip(w,annihilator))for w in M0]==[0]*15+[1]
 dual_det=det([annihilator[4*i:4*i+4]for i in range(4)])
 assert abs(dual_det)==1
 Y.append(dict(vertex=a,determinant=v,word_slots=[w for w,_,_ in B],rows=M0,
  linear_span_annihilator=annihilator,annihilator_det=dual_det))

P=[]
for j,s in enumerate(D[32:],32):
 assert all(len({tuple(d)for d,_ in a})==1 for a in s)
 G=[gcd(*(at1(v)for v in a))for a in s]
 ex=[sum(a[0][0][i]for a in s)for i in (1,3,5)]
 assert ex==[1,0,1] and G==[1,1,1]
 P.append(dict(j=j,numerator_contents_at_111=G,denominator_gap_exponents=ex))
print('unit numerator contents',set(q for s in P for q in s['numerator_contents_at_111']))
(p/'verify_F447_native_core_gauge_depth_uniform.json').write_text(json.dumps(dict(vertices=Y,core_slots=P),indent=2)+'\n')
