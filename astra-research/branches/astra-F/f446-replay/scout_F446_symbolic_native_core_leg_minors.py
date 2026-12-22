"""Exact fraction-free native flattening scouts of the independent D1069 16-core."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from random import Random
import json
from flint import fmpz_mpoly_ctx as Context
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
S=P.read_bytes();assert sha256(S).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(S)['slot_factors'][32:]
ctx=Context.get(('t0','t1','t2'),'lex');o=ctx.constant(1);z=ctx.constant(0)
V=[]
for a in range(3):
 assert all(len({tuple(d)for d,_ in s[a]})==1 for s in D)
 V.append([[ctx.from_dict({tuple(k):c for k,c in q[1]})for q in s[a]]for s in D])
def elim(A):
 # Determine rank, exact square minor expression, pivot columns and rows.
 B=[u[:]for u in A];n,m=len(B),len(B[0]);Q=list(range(n));K=[];w=o;eps=1;N=0
 for j in range(m):
  h=next((i for i in range(N,n)if B[i][j]),None)
  if h is None:continue
  if h!=N:
   B[h],B[N]=B[N],B[h];Q[h],Q[N]=Q[N],Q[h];eps*=-1
  K.append(j);v=B[N][j]
  for i in range(N+1,n):
   f=B[i][j]
   for k in range(j+1,m):
    t=v*B[i][k]-f*B[N][k]
    if N:
     B[i][k]=t//w
     assert B[i][k]*w==t
    else:B[i][k]=t
   B[i][j]=z
  N+=1;w=v
  if N==n:break
 return N,Q[:N],K,w*eps
def factor(g):
 c,fs=g.factor()
 return (int(c),[(str(f),int(a))for f,a in fs])
Y=[]
for a in range(3):
 A=list(map(list,zip(*V[a])))
 n,J,K,g=elim(A)
 f=factor(g)
 b,c=(a+1)%3,(a+2)%3
 M=[[V[b][k][i]*V[c][k][j]for k in range(16)]for i,j in product(range(16),repeat=2)]
 W=[i for i,m in enumerate(M)if any(m)]
 # Exact determinant certificate for first rank-full pair minor.
 nn,JJ,KK,gg=elim([M[i]for i in W]);ff=factor(gg)
 JJ=[W[j]for j in JJ]
 print('mode',a,'rank',n,'pivot cols',K, 'det factors',f,'pair rank',nn,'pair determinant',ff,flush=True)
 Y.append(dict(mode=a,leg_rank=n,leg_pivot_rows=J,leg_pivot_cols=K,leg_minor=f,pair_rank=nn,pair_pivot_rows=JJ,pair_pivot_cols=KK,pair_minor=ff))
(p/'scout_F446_symbolic_native_core_leg_minors.json').write_text(json.dumps(Y,indent=2)+'\n')
