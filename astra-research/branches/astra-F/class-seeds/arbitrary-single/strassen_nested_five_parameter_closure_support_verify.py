#!/usr/bin/env python3
"""Check parameter-eliminated polynomial identities for all recorded slot supports."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys,json
P=Path(__file__).resolve().parent
S={'__file__':str(P/'strassen_nested_five_parameter_integral_linear_cycles.py')}
exec(compile(Path(S['__file__']).read_text().split('Rows=[];Labels=[];C=[]')[0],S['__file__'],'exec'),S)
labels=S['PATTERNS'];M=S['M'];den2=S['den2'];fmpq=S['fmpq'];v2=S['v2'];zz=S['zz'];ctx=S['ctx']
F=Path(sys.argv[1]);D=json.load(F.open());C=D['certificates'];certs=set()
def slotbits(i,j):return (1<<i)|(1<<j) if i>=0 else 0
@lru_cache(None)
def direct(i,j,k):
 if i<0:
  assert (i,j,k)==(-1,-1,-1)
  return den2
 if k=='single':paths=[[(m,i) for m in range(3)]]
 else:paths=[[(a,(i,j)[b]) for a,b in l] for l in labels[k]]
 N=ctx.constant(1)
 for path in paths:
  u=zz;ln=len(path)
  for ix in product(range(4),repeat=ln):
   z=ctx.constant(1)
   for t,(m,i) in enumerate(path):
    x=M[m][i][4*ix[t]+ix[(t+1)%ln]]
    if not x:break
    z*=x
   else:u+=z
  N*=u
 return N*S['den'] if k=='single' else N
for row in C:
 (n,a),(m,b)=row['target_names'];assert n==m and a in (-1,1) and b==0
 R=[]
 S0=0
 for Q in row['proof_contractions']:
  r=zz
  for i,j,k,c in Q:
   z=fmpq(c);assert v2(z)>=0
   S0|=slotbits(i,j);r+=z*direct(i,j,k)
  R.append(r)
 assert S0==row['support'] and not S0&row['assumed_bad']
 X,Y=R;assert not X*(X-den2)*Y+a*(2*X-den2)*den2*den2
 certs.add(S0)
R=[]
for x in sorted(certs,key=lambda z:(z.bit_count(),z)):
 if not any(y&x==y for y in R):R.append(x)
def bits(x):
 while x:t=x&-x;yield t.bit_length()-1;x^=t
def lb(a):
 m=0;n=0
 for x in a:
  if not x&m:m|=x;n+=1
 return n
@lru_cache(None)
def hit(A,n):
 if not A:return 0
 if n==0 or lb(A)>n:return -1
 for j in sorted(bits(A[0]),key=lambda j:-sum(x>>j&1 for x in A)):
  v=hit(tuple(z for z in A if not z>>j&1),n-1)
  if v>=0:return v|(1<<j)
 return -1
k=D['proved_lower_fractionality'];assert k>=1 and hit(tuple(R),k-1)<0
example=hit(tuple(R),k);assert example>=0 and all(example&z for z in R)
print(f'{len(C)} support certificates, {len(certs)} distinct, {len(R)} minimal; independently verified minimum hitting set {k}; exact scalar identities {direct.cache_info().currsize}',flush=True)
(P/f'strassen_nested_five_parameter_closure_support_verify_{k}_m0.json').write_text(json.dumps({'certificates':len(C),'minimum_hitting':k,'verified_minimal_supports':R,'verified_distinct_contractions':direct.cache_info().currsize},indent=1)+chr(10))
