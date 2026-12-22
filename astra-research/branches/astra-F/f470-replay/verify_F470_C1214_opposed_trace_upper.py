"""Independent explicit ordered Laurent replay for the two opposed width-four trace cuts."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
import json
p=Path(__file__).parent
A=list(product((1,2),repeat=2))
B=[(i,j)for i,j in product((1,2),range(1,5))if(i,j)!=(2,2)]
C=[(i,j)for i,j in product((1,2),range(1,5))if(i,j)!=(2,4)]
def basis(seq):return [tuple(map(int,x))for x in seq]
S=[A,B,C]
def vec(*terms):
 return {(tuple(map(int,s)),0):v for s,v in terms}
def Q0(x,y):return x+y
D4=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
Y=[]
for field in ('Q','F4'):
 add=(lambda x,y:x^y)if field=='F4'else Q0
 mul=(lambda x,y:D4[x][y])if field=='F4'else(lambda x,y:x*y)
 plus1=1;minus1=1 if field=='F4'else -1
 def target(j0):
  T={}
  for i,k,j in product((1,2),(1,2),j0):
   cc,b0,x0=(i,j),(k,j),(i,k);v=plus1
   if b0==(2,2):b0=(1,1);v=mul(v,minus1)
   if cc==(2,4):cc=(1,3);v=mul(v,minus1)
   T[x0,b0,cc,0]=v
  return T
 def ext(U,offset=0):
  T={}
  for s in U:
   for q in product(*(a.items()for a in s)):
    lab=tuple(t[0][0]for t in q);ex=sum(t[0][1]for t in q)+offset
    assert all(v in a for v,a in zip(lab,S))
    k=lab+(ex,)
    v=mul(q[0][1],mul(q[1][1],q[2][1]))
    T[k]=add(T.get(k,0),v)
  return T
 def norm(T):return {k:v for k,v in T.items()if v}
 def sumall(*S):
  T={}
  for a in S:
   for k,v in a.items():T[k]=add(T.get(k,0),v)
  return norm(T)
 if field=='Q':
  b=vec(('12',1),('21',1))
  h=Q(1,2)
  L=[
   (vec(('11',h),('12',h)),vec(('11',1),('21',1)),vec(('11',1),('12',-1))),
   (vec(('11',h),('12',-h)),vec(('11',1),('21',-1)),vec(('11',1),('12',1))),
   (vec(('21',h),('22',-h)),vec(('11',1),('12',1)),vec(('21',1),('22',1))),
   (vec(('21',h),('22',h)),vec(('11',1),('12',-1)),vec(('21',1),('22',-1)))]
 else:
  b=vec(('11',1),('12',1),('21',1))
  L=[]
  for a in [2,3]:
   q=a^1
   L.extend([(vec(('11',a),('12',1)),vec(('11',1),('21',q)),vec(('11',1),('12',a))),
             (vec(('21',1),('22',a)),vec(('11',1),('12',q)),vec(('22',1),('21',a)))])
 a1=vec(('11',1));a2=vec(('22',1));v1=vec(('12',1));v2=vec(('21',1))
 a12=vec(('11',minus1),('22',minus1))
 tail=[(a1,b,v1),(a2,b,v2)]
 assert sumall(ext(L),ext(tail))==target((1,2))
 def shift(g):
  return {((i,j+2),n):v for ((i,j),n),v in g.items()}
 def mirror(s):
  a,b,c=s
  return {( (j,i),n):v for ((i,j),n),v in a.items()},shift(c),shift(b)
 R=[mirror(s)for s in L]
 assert sumall(ext(R),ext([mirror(s)for s in tail]))==target((3,4))
 _,u1,c=mirror(tail[0]);_,u2,cc=mirror(tail[1]);assert c==cc
 def kick(x,y):
  return {**x,**{(z,e+1):v for (z,e),v in y.items()}}
 P=[(a1,kick(b,u1),kick(c,v1)),(a2,kick(b,u2),kick(c,v2)),(a12,b,c)]
 T=sumall(ext(L+R),ext(P,-1))
 assert len(L+R+P)==11
 assert all(-1<=a[-1]<=1 for a in T)
 assert {k:v for k,v in T.items()if k[-1]<=0}==target((1,2,3,4))
 assert {k:v for k,v in T.items()if k[-1]==1}=={((1,1),(1,4),(1,2),1):1,((2,2),(2,3),(2,1),1):1}
 H=Counter(k[-1]for k in T)
 print(field,'588 literal ordered slots verified: negative=0 constant=16 positive=2',flush=True)
 Y.append(dict(field=field,native_ordered_coefficients=4*7*7*3,nonzero_by_order=dict(H)))
# Compare the actual integer split12 on the identical mandatory coordinates.
minus1=-1;mul=lambda x,y:x*y
R=p.parent.parent/'astra-C'/'C-FMM-1211-WIDTH4-TWO-RANKTWO-SPLIT12.json'
raw=R.read_bytes();E=json.loads(raw)
X=[E[k]for k in ('A','B','C')]
assert all(len(Z)==len(s)and all(len(t)==12 and all(type(v)is int for v in t)for t in Z)for Z,s in zip(X,S))
assert all(sum(X[0][i][l]*X[1][j][l]*X[2][k][l]for l in range(12))==target((1,2,3,4)).get((A[i],B[j],C[k],0),0)for i,j,k in product(range(4),range(7),range(7)))
print('known integer split12 equals same literal opposed trace mask')
(p/'verify_F470_C1214_opposed_trace_upper.json').write_text(json.dumps(dict(replays=Y,integer_split12_sha=sha256(raw).hexdigest()),indent=2)+'\n')
