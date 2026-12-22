"""Simplify short gauge invariants symbolically, including true infinity boundaries."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
from flint import fmpq_mpoly_ctx as C
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
ctx=C.get(('t0','t1','t2'),'lex');G=ctx.gens();q=ctx.constant(0)
W=tuple(z for u in G for z in (u,u-1))
def mat(A,B):return [sum((A[4*i+k]*B[4*k+j]for k in range(4)),q)for i,j in product(range(4),repeat=2)]
def T(A):return sum((A[i]for i in range(0,16,5)),q)
N=[[ [ctx.from_dict({tuple(k):c for k,c in L})for _,L in a]for a in s]for s in D]
E=[[sum(a[0][0][i]for a in s)for i in range(6)]for s in D]
def simplify(q0,e):
 e=list(e)
 for j,u in enumerate(W):
  while e[j]>0:
   a,b=divmod(q0,u)
   if b:break
   q0=a;e[j]-=1
 return (q0,e)
L=json.loads((p/'scout_F459_boundary_stable_lattices.json').read_text())
Y=[]
for d in L:
 for a in d['certs']:
  if 'tr'not in a:continue
  j=a['a'];_,r,s,_=a['tr']
  A=mat(mat(N[r][j],N[r][(j+1)%3]),N[r][(j+2)%3])
  B=mat(mat(N[s][j],N[s][(j+1)%3]),N[s][(j+2)%3])
  U,H=simplify(T(mat(A,B)),[x+y for x,y in zip(E[r],E[s])])
  print(d['state'],j,r,s,str(U),H,flush=True)
  Y.append(dict(state=d['state'],vertex=j,slots=[r,s],num=[(list(map(int,k)),str(v))for k,v in U.to_dict().items()],den=H))
(p/'scout_F460_symbolic_trace_obstructions.json').write_text(json.dumps(Y,indent=2)+'\n')
