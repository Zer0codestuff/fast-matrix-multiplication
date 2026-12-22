"""Find the exact allowable middle-row space of the fixed D887 outer-channel tapes."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from flint import fmpz_mat as M, fmpq as Q, fmpq_mat as F, fmpq_mpoly_ctx as C
from math import gcd,lcm
import numpy as np
import json,sys
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D887-DPS48-five-parameter-splice.json'
raw=P.read_bytes();D=json.loads(raw)
r=D['channels_per_slot'];pre=np.cumsum([0]+r)[:-1]
ix=[(t,u,v,w)for t,rr in enumerate(r)for u,v,w in product(range(rr),repeat=3)]
assert len(ix)==160
L0=[]
baseonly="--base" in sys.argv
assert sha256(raw).hexdigest()=="658de66471f71b6b447a1388f005c9c3d684a8103679e9d7eb2b533843f7a1a3"
for a in (0,1,2):
 b=(a-1)%3
 Z=D['local_vertex_tapes'][a];g=Z['scale']
 def data(z):
  V={}
  for k,s in z:
   W=np.zeros((sum(r),4),dtype=np.int64)
   for i,x in s:W[i//4,i%4]=x
   V[tuple(k)]=W
  return V
 L,R=data(Z['L_channels']),data(Z['R_channels'])
 d=dict((tuple(k),v)for k,v in D['denominators'][a])
 il=[pre[h[0]]+h[1+a]for h in ix];ir=[pre[h[0]]+h[1+b]for h in ix]
 B={}
 for (i,j),A in L.items():
  for (k,l),W in R.items():
   t=(i+k,j+l)
   if t not in B:B[t]=np.zeros((16,161),dtype=np.int64)
   B[t][:,:160]+=(A[il,:,None]*W[ir,None,:]).reshape(160,16).T
 for (i,j),v in d.items():
  for (k,l),w in d.items():
   t=(i+k,j+l)
   if t not in B:B[t]=np.zeros((16,161),dtype=np.int64)
   B[t][:,160]+=g*g*v*w*np.eye(4,dtype=np.int64).ravel()*(-1 if a==2 else 1)
 Dk={k:i for i,k in enumerate(sorted(B))}
 assert sorted(B)==[tuple(k)for k in Z['monomial_keys']]
 L0.append((B[0,0] if baseonly else np.vstack([B[k]for k in sorted(B)])[Z['selected_rows']],L,R,g,d))
K0=np.vstack([np.multiply(x,L0[2][0])for x in L0[0][0]])
# Middle rows replicate one unobserved (mode 2 leg) channel.
J=[(j,v,u)for j,k in enumerate(r)for v,u in product(range(k),repeat=2)]
idx=[J.index((j,v,u))for j,u,v,w in ix]+[len(J)]
K=np.zeros((len(K0),len(J)+1),dtype=np.int64)
for i,j in enumerate(idx):K[:,j]+=K0[:,i]
A0=M(K.tolist())
A,den,rank=A0.rref()
A=M([[A[i,j]for j in range(len(J)+1)]for i in range(rank)])
core=list(range(32,len(J)))
B=M([[A[i,j]for j in core]for i in range(rank)])
N,n=B.transpose().nullspace()
C0=M([[N[i,j]for j in range(n)]for i in range(rank)]).transpose()*A
if n:
 Z=np.array(C0.entries(),dtype=object).reshape(n,len(J)+1)
 assert not any(Z[:,32:-1].flat)
 W=F([[Q(int(v))for v in list(h[:32])+[h[-1]]]for h in Z])
 W,k=W.rref()
else: k=0
print('constraints',A0.nrows(),len(J)+1,'rank',rank,'core rank',rank-n,'remaining exterior+identity relations',k,flush=True)
rows=[]
for i in range(k):
 d=lcm(*(int(W[i,j].denominator)for j in range(33)))
 w=[int(W[i,j]*d) for j in range(33)]
 r0=[(j,v)for j,v in enumerate(w)if v]
 rows.append(r0)
 print(r0)
# We permit any compatible physical conjugation at the middle: conjugating
# the whole row relation preserves it because the last channel is I.
P1=p.parent.parent/'astra-D'/'verify-D948-DPS48-explicit-palette-torus.json'
P1=P1.read_bytes();assert sha256(P1).hexdigest()=="63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8"
S=json.loads(P1)['per_vertex'][1]['slot_projectors']
assert len(S)==32
weights=[]
L,R,g,d=L0[1][1:]
for i in range(32):
 w=Q(int(np.dot(L[0,0][i],R[0,0][i])),g*g*d[0,0]**2)
 assert w
 weights.append(w)
V=C.get(('x','y'),'lex');o=V.constant(1);x,y=V.gens()
def pol(f):
 a=V.constant(0)
 for s in f.replace(' ','').replace('-', '+-').split('+'):
  if not s:continue
  t=V.constant(-1 if s.startswith('-')else 1)
  for m in s.lstrip('-').split('*'):
   if m=='x':t*=x
   elif m=='y':t*=y
   elif m.startswith('x^'):t*=x**int(m[2:])
   elif m.startswith('y^'):t*=y**int(m[2:])
   else:t*=Q(m)
  a+=t
 return a
PP=[(pol(S[i]['trace_denominator']),[pol(z)*weights[i]for z in S[i]['outer_numerator']])for i in range(32)]+[(o,[V.constant(int(i%5==0))for i in range(16)])]
J0=[]
raw_n=[]
for l,row in enumerate(rows):
 den=o
 for i,v in row:
  d=PP[i][0];den=den*(d//den.gcd(d))
 for j in range(16):
  num=sum((v*PP[i][1][j]*(den//PP[i][0])for i,v in row),V.constant(0))
  assert not num or num%(x*y-o)==0
  if num:
   g0=num.gcd(den);q=num//g0;d0=den//g0
   raw_n.append(q)
   J0.append((l,j,str(q),str(d0)))
gs=raw_n[0]
for f in raw_n[1:]:gs=gs.gcd(f)
print('obstruction matrix coefficients',len(J0),'gcd',gs,'short examples',sorted(J0,key=lambda q:len(str(q)))[:10],flush=True)
Bker,nu=B.nullspace();assert nu==1
free=[(j-32,str(Bker[j-32,0]))for j in core if Bker[j-32,0]]
print('core null support coordinate offsets',free)
out=p/('verify_F480_D887_fixed_outer_channels_obstruction'+('_base' if baseonly else '')+'.json')
out.write_text(json.dumps(dict(source_sha256=sha256(raw).hexdigest(),matrix_shape=K.shape,rank=rank,core_rank=rank-n,core_kernel_entries=free,exterior_relations=rows,nonzero_middle_equations=J0,numerator_gcd=str(gs)),indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest())
