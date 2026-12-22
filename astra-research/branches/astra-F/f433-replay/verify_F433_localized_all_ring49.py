"""Place every factor on the two incident vertex variables and verify full Laurent 49 identity."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from collections import Counter
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D956-DPS48-exterior-exceptional-divisor.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458'
D=json.loads(raw)
Q=json.loads((p/'verify_F433_universal_exceptional_17.json').read_text())
assert not Q['failed'] and Q['integ']==17
S=[[[{tuple(h):int(v)for h,v in f}for f in a]for a in s]for s in Q['slots']]
def mult(A,B):
 Q0={}
 for e,v in A.items():
  for f,w in B.items():
   h=tuple(x+y for x,y in zip(e,f));Q0[h]=Q0.get(h,0)+v*w
 return {h:v for h,v in Q0.items()if v}
def add(A,B,c=1):
 for h,v in B.items():A[h]=A.get(h,0)+c*v
reloc=0
for s in S:
 for a in range(3):
  b=(a+2)%3
  E={k[b] for q in s[a]for k in q}
  assert len(E)==1
  n=E.pop()
  if not n:continue
  t=tuple((n if j==b else 0)for j in range(3))
  v=tuple(-z for z in t)
  s[a]=[mult(q,{v:1})for q in s[a]]
  j=(a+1)%3
  s[j]=[mult(q,{t:1})for q in s[j]]
  reloc+=1
assert reloc==7
E0=[(1,0,0),(0,1,0),(0,0,1)]
U=[[[{tuple((k-o)*z for z in E0[a]):int(v)*int(d) for k,v in enumerate(q)if int(v)}
     for q in s['num']]
    for s in D['axes'][a]['slot_limits'] for qD in [[(k,v)for k,v in enumerate(s['den'])if int(v)]] if len(qD)==1
    for o,d in qD]
   for a in range(3)]
assert all(len(u)==32 for u in U)
rows=[]
for a in range(3):
 V=[]
 for M in U[a]:
  i,j=next((i,j)for i,j in product(range(4),repeat=2)if len(M[4*i+j])==1 and abs(next(iter(M[4*i+j].values())))==1)
  g,c=next(iter(M[4*i+j].items()))
  inv={tuple(-k for k in g):c}
  A=[M[4*i0+j]for i0 in range(4)]
  B=[mult(M[4*i+j0],inv)for j0 in range(4)]
  assert list(mult(u,v)for u,v in product(A,B))==M
  V.append((A,B))
 rows.append(V)
E=[]
for j in range(32):
 E.append([list(mult(u,v)for u,v in product(rows[a][j][0],rows[(a+1)%3][j][1]))for a in range(3)])
ALL=E+S
assert all(all(all(h[(a+2)%3]==0 for h in q)for a in range(3)for q in s[a])for s in ALL)
N=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
val={}
for i,j,k in product(range(16),repeat=3):
 R={(0,0,0):-int((i,j,k)in N)}
 for s in ALL:add(R,mult(mult(s[0][i],s[1][j]),s[2][k]))
 assert not any(R.values())
for a in range(3):
 H=[int(any(len(q)==1 and abs(next(iter(q.values())))==1 for q in s[a]))for s in ALL]
 val[a]=[sum(H[:32]),sum(H[32:])]
 print('vertex-mode',a,'individual unit monomial pivots',val[a])
def sf(s):
 return [[[ (h,v)for h,v in sorted(f.items())]for f in a]for a in s]
(p/'verify_F433_localized_all_ring49.json').write_text(json.dumps(dict(rectangular_native_outer=[4,4,4],slots=[sf(s)for s in ALL],exterior=32,core=17,local_relocations=reloc,unit_pivots=val,checked_symbolic=4096),separators=(',',':'))+'\n')
print('verified all 4,096 full Laurent identities after local relocation and exterior factorization')
