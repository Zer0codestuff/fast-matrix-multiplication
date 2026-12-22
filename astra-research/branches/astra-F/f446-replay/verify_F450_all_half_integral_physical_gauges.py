"""Complete 2-adic spread-one lattice census at original native D1069 core."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
from math import lcm,prod
from hashlib import sha256
from collections import Counter
import json,numpy as np
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
def at(t,v):
 e,L=v
 return Q(sum(c*prod(t[i]**j for i,j in enumerate(g))for g,c in L),prod(x**j for x,j in zip([q for u in t for q in (u,u-1)],e)))
def inv(M):
 R=[[Q(x)for x in r]+[Q(i==j)for j in range(4)]for i,r in enumerate(M)]
 for j in range(4):
  k=next(i for i in range(j,4)if R[i][j]);R[j],R[k]=R[k],R[j]
  x=R[j][j];R[j]=[z/x for z in R[j]]
  for i in range(4):
   if i!=j:
    f=R[i][j];R[i]=[x-f*y for x,y in zip(R[i],R[j])]
 assert all(x.denominator==1 for r in R for x in r)
 return [[int(x)for x in r[4:]]for r in R]
L=[]
# Unique RREF row basis of the reduction space W, transposed into columns.
for d in range(1,5):
 for J in combinations(range(4),d):
  E=[j for j in range(4)if j not in J]
  I=[(i,j)for i,k in enumerate(J)for j in E if k<j]
  for x in product((0,1),repeat=len(I)):
   rows=[[int(k==j)for j in range(4)]for k in J]
   for (i,j),v in zip(I,x):rows[i][j]=v
   C=rows+[[int(j==h)for j in range(4)]for h in E]
   B=list(map(list,zip(*C)));H=inv(B)
   L.append(dict(W=[''.join(map(str,r))for r in rows], lift=B,inverse=H,e=[0]*d+[1]*(4-d)))
assert len(L)==66 and len({tuple(x['W'])for x in L})==66
H=np.array([q['lift']for q in L],dtype=np.int64)
J=np.array([q['inverse']for q in L],dtype=np.int64)
S=np.array([q['e']for q in L],dtype=np.int64)
assert (np.einsum('iab,ibc->iac',J,H)==np.eye(4,dtype=np.int64)).all()
def vals(t):
 A=[[[at(t,v)for v in a]for a in s]for s in D]
 E=np.empty((3,66,66,48),dtype=np.int64)
 for a in range(3):
  den=[lcm(*(v.denominator for v in s[a]))for s in A]
  U=np.array([[int(v*d)for v in s[a]]for s,d in zip(A,den)],dtype=np.int64).reshape(48,4,4)
  assert abs(U).max()*abs(H).max()*abs(J).max()*16<2**62
  B=np.einsum('nih,shw,mwk->nmsik',J,U,H)
  P=abs(B);Q0=np.zeros_like(P)
  mask=P!=0
  while np.any(mask & ((P&1)==0)):
   live=mask&((P&1)==0);P[live]>>=1;Q0[live]+=1
  Q0[~mask]=1000
  den0=np.array([(d&-d).bit_length()-1 for d in den],dtype=np.int64)
  E[a]=(Q0-S[:,None,None,:,None]+S[None,:,None,None,:]).min(axis=(3,4))-den0[None,None,:]
 return E
out=[]
for t in [(-1,-1,-1),(-1,1,-1),(3,1,3)]:
 E=vals(t);C=Counter();W=[];best=-1000
 for a,b in product(range(66),repeat=2):
  R=E[0,a,b]+E[1,b,:]+E[2,:,a]
  V=R.min(axis=1)
  C.update(map(int,V))
  z=int(V.max())
  if z<best:continue
  if z>best:best=z;W=[]
  for c in np.flatnonzero(V==z):
   W.append((a,b,int(c),sorted(Counter(map(int,R[c])).items())))
 assert sum(C.values())==66**3
 print('t',t,'worst valuations histogram',sorted(C.items()),'best',best,'witnesses',len(W),'first',W[:6],flush=True)
 out.append(dict(t=t,histogram=sorted(C.items()),max_min_valuation=best,witnesses=W[:64],witness_count=len(W)))
(p/'verify_F450_all_half_integral_physical_gauges.json').write_text(json.dumps(dict(lattices=L,result=out),indent=2)+'\n')

# Direct exact integer numerator tape at the unique original physical lattice triple.
def mm(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def flat(A):return [v for a in A for v in a]
def prim(s):
 B=[];content=2*Q(1)
 for a in s:
  L=lcm(*(v.denominator for v in a));Z=[int(x*L)for x in a];g=0
  from math import gcd
  g=gcd(*Z);assert g
  B.append([u//g for u in Z]);content*=Q(g,L)
 assert content.denominator==1 and content.numerator%2!=0
 B[2]=[v*int(content)for v in B[2]]
 return B
U=[]
for t in [(-1,-1,-1),(-1,1,-1)]:
 found=next(a for a in out if tuple(a['t'])==t)
 assert found['witness_count']==1 and found['max_min_valuation']==-1
 ix=found['witnesses'][0][:3]
 N=[L[i]for i in ix]
 G=[flat([[Q(v,2**e)for v in a]for a,e in zip(q['inverse'],q['e'])])for q in N]
 Hh=[flat([[Q(v*2**e)for v,e in zip(a,q['e'])]for a in q['lift']])for q in N]
 assert all(mm(g,h)==[int(i%5==0)for i in range(16)]for g,h in zip(G,Hh))
 R=[[[at(t,v)for v in a]for a in s]for s in D]
 F=[prim([mm(mm(G[a],s[a]),Hh[(a+1)%3])for a in range(3)])for s in R]
 T={(4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3)}
 assert len(F)==48 and all(all(any(v%2 for v in a)for a in s)for s in F)
 for x in product(range(16),repeat=3):
  assert sum(prod(s[a][x[a]]for a in range(3))for s in F)==2*int(x in T)
 U.append(dict(t=t,physical_lattices=N,two_M4_48_integer_atoms=F,checked=4096,max_abs=max(abs(v)for s in F for a in s for v in a)))
 print(t,'verified 4096 doubled coordinates, max abs',U[-1]['max_abs'], 'gauge 1',N[1],flush=True)
(p/'verify_F450_double_M4_integer48.json').write_text(json.dumps(U,separators=(',',':'))+'\n')
