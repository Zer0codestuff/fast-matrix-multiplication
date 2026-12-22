"""Recover the descent of the exact five-parameter D887 tape to D948 palette labels."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
from flint import fmpq as Q,fmpq_mpoly_ctx as C
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D887-DPS48-five-parameter-splice.json'
raw=P.read_bytes();D=json.loads(raw)
ctx=C.get(('u','v'),'lex');o=ctx.constant(1);zero=ctx.constant(0)
V=ctx.gens()
def poly(z):return ctx.from_dict({tuple(k):int(c)for k,c in z})
def mat(A,B):return [sum((A[4*i+k]*B[4*k+j]for k in range(4)),zero)for i,j in product(range(4),repeat=2)]
pairs=[[(2,7),(6,13)],[(1,29),(5,11)],[(1,27),(0,30)]]
Y=[]
for a,s in enumerate(D['local_vertex_tapes']):
 d=poly(D['denominators'][a])*int(s['scale'])
 def vec(key):
  R=[[{}for k in range(4)]for h in range(64)]
  for i,s0 in s[key]:
   for k,v in s0:R[k//4][k%4][tuple(i)]=int(v)
  return [[ctx.from_dict(z)for z in R[h]]for h in range(64)]
 L,R=vec('L_channels'),vec('R_channels')
 P=[[(x*y)for x,y in product(u,v)]for u,v in zip(L[:32],R[:32])]
 tr=[sum((u[j]for j in range(0,16,5)),zero)for u in P]
 print(a,'trace-one count',sum(u==d*d for u in tr),'different traces',len({str(u)for u in tr}),flush=True)
 V0=[]
 for i0,c0 in enumerate(tr):
  h0=c0.gcd(d*d);q0=c0//h0;e0=(d*d)//h0
  V0.append((q0,e0))
 L=[(j,str(n),str(d))for j,(n,d)in enumerate(V0)if max(n.total_degree(),d.total_degree())>0]
 print('NONCONSTANT slot weights',a,L[:4],flush=True)
 tr0=[(str(n),str(d))for n,d in V0]
 Z=[]
 for (i,j)in pairs[a]:
  q=sum((P[i][4*r+s]*P[j][4*s+r]for r,s in product(range(4),repeat=2)),zero)
  z=tr[i]*tr[j];h=z.gcd(q)
  n0=q//h;d0=z//h
  assert n0*h==q and d0*h==z
  m=d0.leading_coefficient();n0/=m;d0/=m
  print(a,i,j,'num=',n0,'den=',d0,flush=True)
  Z.append((str(n0),str(d0)))
 Y.append(dict(coordinates=Z,nonconstant_local_trace=L,local_trace_ratios=tr0))
(p/'verify_F475_D887_D948_coordinates.json').write_text(json.dumps(Y,indent=2)+'\n')
