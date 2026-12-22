"""Linear complete mod-4 lift test for every supplied binary 17-core factor packet."""
from pathlib import Path
from itertools import product
from math import prod
from fractions import Fraction
from hashlib import sha256
import json,re
p=Path(__file__).parent
B=p.parent.parent/'astra-D'
QB=B/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=QB.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
J=json.loads((p/'verify_F428_D961_rank17.json').read_text())
U=J['concise_mode_axes']
const=(-1,-2,-1,-2,-1,-2)
def sign(x):
 e,L=x
 return Fraction(sum(v*(-1)**sum(g)for g,v in L), prod(q**n for q,n in zip(const,e)))
L=[[tuple(sign(x)for x in a)for a in s]for s in D[32:]]
R=[sum(prod(s[a][t[a]]for a in range(3))for s in L)for t in product(range(16),repeat=3)]
assert all(x.denominator==1 for x in R)
R=[v.numerator for v in R]
Dn=json.loads((B/'verify-D961-DPS48-universal-binary-residual.json').read_text())
E=dict(Dn['full_integral_nonzero_residual'])
R0=[E.get(i,0)for i in range(4096)]
C0=[R[256*i+16*j+k]for i,j,k in product(*U)]
C1=[R0[256*i+16*j+k]for i,j,k in product(*U)]
def index(t):return 64*t[0]+8*t[1]+t[2]
def inv(M):
 n=len(M)
 Z=[list(map(Fraction,v))+[Fraction(i==j)for j in range(n)]for i,v in enumerate(M)]
 for j in range(n):
  t=next(i for i in range(j,n)if Z[i][j]);Z[t],Z[j]=Z[j],Z[t]
  d=Z[j][j];Z[j]=[z/d for z in Z[j]]
  for i in range(n):
   if i!=j:
    d=Z[i][j];Z[i]=[x-d*y for x,y in zip(Z[i],Z[j])]
 return [v[n:]for v in Z]
def piv(e):
 Z={};J=[]
 for j,s in enumerate(e):
  v=s
  while v:
   k=v.bit_length()-1
   if k in Z:v^=Z[k]
   else:Z[k]=v;J.append(j);break
 return J
def maps(R):
 V=[]
 for a in range(3):
  C=[]
  for i,j in product(range(16),repeat=2):
   x=[0]*3;x[(a+1)%3]=i;x[(a+2)%3]=j
   y=[]
   for t in range(16):
    x[a]=t;y.append(R[256*x[0]+16*x[1]+x[2]])
   C.append(y)
  r=piv(sum((v[t]%2)<<j for j,t in enumerate(U[a]))for v in C)
  assert len(r)==8
  M=inv([[C[j][i]for j in r]for i in U[a]])
  L=[[sum(C[j][i]*M[k][c] for k,j in enumerate(r)) for c in range(8)]for i in range(16)]
  if [[sum(L[i][k]*v[U[a][k]]for k in range(8))for i in range(16)]for v in C]!=C:return None
  V.append([[int(t) if t.denominator==1 else str(t)for t in v]for v in L])
 return V
def bit(S):return sum(u<<i for i,u in enumerate(S))
def dot(x,y):return (x&y).bit_count()%2
def support(k):return [j for j in range(8)if k>>j&1]
def coeff(Q):
 Z=[0]*512
 for v in Q:
  for t in product(*map(support,v)):Z[index(t)]+=1
 return Z
def jac(Q):
 J=[]
 for u in Q:
  for a in range(3):
   for j in range(8):
    J.append(sum(1<<index(t)for t in product(*[support(v)if h!=a else [j]for h,v in enumerate(u)])))
 return J
def test(Q):
 J=jac(Q)
 S=coeff(Q)
 P={}
 for i,v in enumerate(J):
  q=1<<i
  while v:
   k=v.bit_length()-1
   if k in P:
    x,y=P[k];v^=x;q^=y
   else:P[k]=(v,q);break
 C=[]
 for X in (C0,C1):
  assert all((u-v)%2==0 for u,v in zip(X,S))
  rhs=bit(((u-v)//2%2 for u,v in zip(X,S)))
  v=rhs;s=0
  while v:
   k=v.bit_length()-1
   if k in P:
    x,y=P[k];v^=x;s^=y
   else:break
  if not v:
   Q1=[tuple(tuple((u>>j&1)+2*(s>>(24*i+8*a+j)&1)for j in range(8))for a,u in enumerate(t))for i,t in enumerate(Q)]
   assert all((X[index(w)]-sum(prod(s[a][x]for a,x in enumerate(w))for s in Q1))%4==0 for w in product(range(8),repeat=3))
   C.append(dict(lift=True,factors=Q1))
  else:
   k=v.bit_length()-1
   w=1<<k
   for j in sorted(P):
    x,_=P[j]
    if dot(w,x):w^=1<<j
   assert not any(dot(w,x)for x in J) and dot(w,rhs)
   C.append(dict(lift=False,dual_obstruction_positions=[list(divmod(i,64))+[i%8]for i in range(512)if w>>i&1],dual_mask=str(w)))
 return dict(rank=len(P),results=C)

q=J['binary_slot_factors']
L0=maps(R);L1=maps(R0)
assert L0 is not None
out=dict(D1069_rational_support=L0,D961_rational_support=L1,seed=test(q))
print('D1069 integral maps',all(type(x) is int for s in L0 for r in s for x in r),'D961 rational support rank8',L1 is not None,flush=True)
print('Initial upper witness',out['seed']['rank'],[q['lift']for q in out['seed']['results']],flush=True)
import sys
cts=[0,0];tested=0
if len(sys.argv)>1:
 for line in Path(sys.argv[1]).read_text().splitlines():
  if not re.match(r'^verified flip rank 17 iteration [0-9]+ terms ',line):continue
  Q=[tuple(map(int,v.split(',')))for v in line.split(' terms ',1)[1].split()]
  r=test(Q);tested+=1
  for i,q in enumerate(r['results']):
   if q['lift']:
    cts[i]+=1
    if cts[i]==1:out[f'first_lift_{i}']=dict(terms=Q,lift=q)
out['tested']=tested;out['pass_counts']=cts
print('sampled',tested,'lift counts modulo4',cts,flush=True)
(p/'scout_F428_rank17_Mod4_lifts.json').write_text(json.dumps(out,indent=2)+'\n')
