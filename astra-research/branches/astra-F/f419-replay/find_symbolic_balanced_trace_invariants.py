from collections import defaultdict, Counter
from itertools import permutations,combinations,product
from pathlib import Path
from math import gcd
import json,numpy as np
P=Path(__file__).parent
D=P.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
Z=json.loads(D.read_text())['slot_factors']
p=101
perm=list(permutations(range(3)))
trip=np.array(list(combinations(range(48),3)),dtype=np.int64)
motifs=np.empty((len(trip)*36,3,3),dtype=np.int64)
i=0
for a,b in product(perm,repeat=2):
 n=len(trip);motifs[i:i+n]=np.stack((trip,trip[:,a],trip[:,b]),axis=-1);i+=n
def val(leg,U):
 x=[]
 for e,poly in leg:
  t=sum(v*prod(pow(z,h,p)for z,h in zip(U,k))for k,v in poly)
  u=prod(pow(U[i//2]-(i%2),q,p) for i,q in enumerate(e))%p
  x.append(t*pow(u,-1,p)%p)
 return np.array(x,dtype=np.int64).reshape(4,4)
def prod(a):
 q=1
 for z in a:q*=z
 return q
def data(q):
 L=[[val(A,q)for A in S]for S in Z]
 A,B,C=[np.array([M[a]for M in L])for a in range(3)]
 T=np.einsum('iab,jbc,kca->ijk',A,B,C)%p
 return (T[motifs[:,0,0],motifs[:,0,1],motifs[:,0,2]]
          *T[motifs[:,1,0],motifs[:,1,1],motifs[:,1,2]]
          *T[motifs[:,2,0],motifs[:,2,1],motifs[:,2,2]])%p
points=((-1,-1,-1),(2,3,4),(5,7,9),(-3,6,8),(-7,13,4),(17,19,23))
finger=[data(q) for q in points]
cand={}
for i in range(3):
 for u,v in product(range(-2,3),repeat=2):
  if not (u or v):continue
  t=[0]*6;t[2*i]=u;t[2*i+1]=v;cand[tuple(t)]=str((i,u,v))
for i,j in combinations(range(6),2):
 for u,v in product((-1,1),repeat=2):
  t=[0]*6;t[i]=u;t[j]=v;cand[tuple(t)]=str((i,j,u,v))
def mult(P,Q):
 R=defaultdict(int)
 for u,a in P.items():
  for v,b in Q.items():R[tuple(x+y for x,y in zip(u,v))]+=a*b
 return {u:a for u,a in R.items() if a}
def plus(P,Q,sgn):
 R=P.copy()
 for u,a in Q.items():R[u]=R.get(u,0)+sgn*a
 return {u:a for u,a in R.items()if a}
def remove_t(A,i):
 if not A or any(u[i]==0 for u in A):return
 return {tuple(x-int(j==i)for j,x in enumerate(u)):a for u,a in A.items()}
def remove_t1(A,i):
 if not A:return
 R=A.copy();Q={}
 while R:
  u=max(R,key=lambda x:x[i]);a=R.pop(u)
  if u[i]==0:return
  v=list(u);v[i]-=1;v=tuple(v);Q[v]=a
  z=R.get(v,0)+a
  if z:R[v]=z
  else:R.pop(v,None)
 return Q
def reduce_rat(R,D):
 D=list(D)
 for i in range(6):
  while D[i]>0:
   Q=remove_t1(R,i//2) if i%2 else remove_t(R,i//2)
   if not Q:break
   R=Q;D[i]-=1
 return R,D
def coeffs(S):
 Y=[];d=S[0][0]
 for e,c in S:
  assert e==d
  Y.append({tuple(u):v for u,v in c})
 return Y,d
F=[[coeffs(S) for S in L]for L in Z]
def trace(B):
 A,C,D=[F[int(i)][a]for a,i in enumerate(B)]
 P={}
 for a,b,c in product(range(4),repeat=3):
  P=plus(P,mult(mult(A[0][4*a+b],C[0][4*b+c]),D[0][4*c+a]),1)
 return reduce_rat(P,[sum(x)for x in zip(A[1],C[1],D[1])])
def inv_trace(U):
 P={(0,0,0):1};E=[0]*6
 for B in U:
  Q,d=trace(B);P=mult(P,Q);E=[x+y for x,y in zip(E,d)]
 return reduce_rat(P,E)
def target(t,sgn):
 U={(0,0,0):sgn};D=[0]*6
 for i,x in enumerate(t):
  if x<0:D[i]=-x
  else:
   if x>0:
    y=tuple(int(j==i//2)for j in range(3));M={y:1}
    if i%2:M[(0,0,0)]=-1
    for _ in range(x):U=mult(U,M)
 return U,D
records=[]
for t,desc in cand.items():
 q=[prod(pow(z-(i%2),k,p)for i,k in enumerate(t)for z in [a[i//2]])%p for a in points]
 for sign in (1,-1):
  mask=finger[0]==sign*q[0]%p
  for f,z in zip(finger[1:],q[1:]):mask&=f==sign*z%p
  ids=np.flatnonzero(mask)
  if len(ids):
   for j in ids[:50]:
    U=motifs[j].tolist()
    Y=inv_trace(U)
    if Y==target(t,sign):
      records.append({'exponents':t,'sign':sign,'motif':U,'sample_hits':len(ids)})
      break
R={'number_of_balanced_trace_motifs':len(motifs),'target_patterns':len(cand),'exact_matched_invariants':records}
print(json.dumps(R,indent=2))
(P/'symbolic_trace_invariants.json').write_text(json.dumps(R,indent=2)+'\n')

