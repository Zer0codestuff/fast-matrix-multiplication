"""Exact residue certificate for uniform middle-lattice depth tradeoff and char-2 heads."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from collections import Counter
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
H=[1,0,0,0,0,1,0,0,0,1,1,0,1,0,0,1]
J=[1,0,0,0,0,1,0,0,0,-1,1,0,-1,0,0,1]
def mat(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def value(a,deg):
 if deg==0:return sum(c for g,c in a[1])%2
 if deg==1:return sum(c*(g[0]+g[2])for g,c in a[1])%2
def sliceR(V,core):
 AA=[i for i in range(16)if i%4<2];BB=[i for i in range(16)if i//4>=2]
 A,B,C=V
 if core:
  assert not any(A[i]for i in AA) and any(A) and not any(B[i]for i in BB) and any(B) and any(C)
 else:
  assert any(A[i]for i in AA) and any(B[i]for i in BB) and any(C)
def exact(z):
 A,B,C=z
 return sum((A[i]*B[j]*C[k]%2)<<(256*i+16*j+k)for i,j,k in product(range(16),repeat=3))
Y=[]
for i,s in enumerate(D):
 assert all(len({tuple(d)for d,_ in a})==1 for a in s)
 E=[sum(a[0][0][h]for a in s)for h in (1,3,5)]
 assert E==([1,0,1]if i>=32 else [0]*3)
 V=[[[value(a,q)for a in f]for f in s]for q in range(2)]
 for z in V:
  z[0]=[u%2 for u in mat(z[0],H)]
  z[1]=[u%2 for u in mat(J,z[1])]
 sliceR(V[0],i>=32)
 # On t0=t2=1+eps,t1=1 in char2, G1=D^-1*J with D=diag(1,1,eps,eps).
 # Unit parts of denominators are (1+eps)^k with value 1 at eps=0.
 if i<32:
  z=[[u if k%4<2 else 0 for k,u in enumerate(V[0][0])],
     [u if k//4>=2 else 0 for k,u in enumerate(V[0][1])],
     V[0][2]]
 else:
  z=[[V[1][0][k]if k%4<2 else V[0][0][k]for k in range(16)],
     [V[1][1][k]if k//4>=2 else V[0][1][k]for k in range(16)],
     V[0][2]]
 assert all(any(v)for v in z)
 Y.append(z)
R=[exact(z)for z in Y]
assert len(R)==len(set(R))==48
P={};N=[]
for j,r in enumerate(R):
 u=1<<j
 while r:
  k=r.bit_length()-1
  if k not in P:P[k]=(r,u);break
  q,v=P[k];r^=q;u^=v
 if not r:N.append(u)
assert N==[(1<<48)-1]
print('all 48 valuation residues verified; char2 simple-pole heads form one binary circuit, span',len(P))
(p/'verify_F452_uniform_middle_gauge_tradeoff.json').write_text(json.dumps(dict(slots=48,heads_relative_to_char2_balanced_simple_pole=Y,head_span_rank=len(P),sole_dependence='all 48'),separators=(',',':'))+'\n')
