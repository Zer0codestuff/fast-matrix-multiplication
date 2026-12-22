"""One-parameter physical-gauge pole tradeoff on the native D1069 Laurent arc."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from collections import Counter
import json
from flint import fmpz_poly as F
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
H=[1,0,0,0,0,1,0,0,0,1,1,0,1,0,0,1]
J=[1,0,0,0,0,1,0,0,0,-1,1,0,-1,0,0,1]
def mat(A,B):return [sum((A[4*i+k]*B[4*k+j]for k in range(4)),F(0))for i,j in product(range(4),repeat=2)]
def v2(v):
 n=abs(int(v));return (n&-n).bit_length()-1 if n else 10000
def order(f):
 return next((i for i in range(len(f))if f[i]),10000)
S=F([1,1])
# Set t0=t2=1+eps and t1=1.
def at(a):
 e,L=a
 return sum((c*S**(g[0]+g[2])for g,c in L),F(0))
Z=[]
for i,s in enumerate(D):
 assert all(len({tuple(d)for d,_ in a})==1 for a in s)
 E=[a[0][0][1]+a[0][0][5]for a in s]
 M=[list(map(at,a))for a in s]
 M[0]=mat(M[0],H);M[1]=mat(J,M[1])
 assert all(any(M0)for M0 in M)
 Z.append(dict(i=i,exponents=E,orders=[[order(v)for v in a]for a in M],
   mods2=[[next((k for k in range(len(v))if v[k]%2),10000)for v in a]for a in M]))
for c in range(2):
 for q in range(4):
  T=[]
  for s in Z:
   A,B,C=s['orders'if c==0 else 'mods2']
   u=min(v+q*(i%4>=2)for i,v in enumerate(A))
   v=min(w-q*(i//4>=2)for i,w in enumerate(B))
   T.append(u+v+min(C)-sum(s['exponents']))
  print('char2',c,'spread power',q,'exterior',Counter(T[:32]),'core',Counter(T[32:]),flush=True)
(p/'scout_F452_balanced_arc_middle_gauge.json').write_text(json.dumps(Z,indent=2)+'\n')
