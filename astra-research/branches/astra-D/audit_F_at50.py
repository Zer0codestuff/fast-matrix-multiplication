"""Independent exact verification of AlphaTensor 47 -> integer 50 via an invisible-parity completion."""
from collections import Counter
import hashlib,json,math,random
from pathlib import Path
from verify_tensor import check
import numpy as np
F=Path('../astra-F')
P=F/'at50_integer_factors.json';d=json.loads(P.read_text())
assert d['modulus'] is None and d['format']==[4,4,4] and d['count']==50
t=d['terms']; integral=[]
for row in t:
    assert len(row)==3 and all(len(f)==16 and all(type(i) is int for i in f) for f in row)
    integral.append((1,*[[(i,a) for i,a in enumerate(f) if a] for f in row]))
R=check((4,4,4),integral,'Z')
assert R['violations']==0 and R['active_products']==50
key='4,4,4'
N=F/'alphatensor_factorizations_f2.npz'
with np.load(N,allow_pickle=False) as lib:x=lib[key]
assert x.shape==(3,16,47)
def parity(row):return tuple(tuple(a%2 for a in f) for f in row)
seed=[tuple(tuple(int(x[i,j,k]) for j in range(16)) for i in range(3)) for k in range(47)]
actual=list(map(parity,t))
live=[i for i,v in enumerate(actual) if all(any(f) for f in v)]
dead=[i for i,v in enumerate(actual) if not all(any(f) for f in v)]
assert live==list(range(47)) and dead==[47,48,49]
assert all(a==b for a,b in zip(actual[:47],seed,strict=True))
assert Counter(actual[i] for i in live)==Counter(seed)
seedterms=[(1,*[[(i,a) for i,a in enumerate(f) if a] for f in row]) for row in seed]
assert check((4,4,4),seedterms,'2')['violations']==0
coeff=Counter(a for row in t for f in row for a in f if a)
ternary=all(abs(a)<=1 for a in coeff)
# Independent direct evaluation in ordered 2×2 blocks over the integers.
def mul(A,B):
 a,b,c,d=A;e,f,g,h=B
 return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def comb(vec,X):return tuple(sum(a*b[j] for a,b in zip(vec,X)) for j in range(4))
for j in range(4):
 r=random.Random(71393+j)
 A=[tuple(r.randrange(-15,16) for _ in range(4)) for i in range(16)]
 B=[tuple(r.randrange(-15,16) for _ in range(4)) for i in range(16)]
 A[0]=(0,1,0,0);B[0]=(0,0,1,0);assert mul(A[0],B[0])!=mul(B[0],A[0])
 target=[[sum(mul(A[i*4+j],B[j*4+k])[q] for j in range(4)) for q in range(4)] for i in range(4) for k in range(4)]
 trial=[[0]*4 for _ in range(16)]
 for a,b,c in t:
  X=mul(comb(a,A),comb(b,B))
  for i in range(4):
   for k in range(4):
    for q in range(4):trial[i*4+k][q]+=c[k*4+i]*X[q]
 assert target==trial
out=dict(exact=R,coefficients=sorted(coeff.items()),ternary_as_recorded=ternary,
         artifact_sha256=hashlib.sha256(P.read_bytes()).hexdigest(),archive_sha256=hashlib.sha256(N.read_bytes()).hexdigest(),
         identified_baseline='AlphaTensor archive key 4,4,4; exact term order',
         first47_mod2_entrywise_equal=actual[:47]==seed,remaining_even_factors_by_product=[[j for j,f in enumerate(actual[i]) if not any(f)] for i in dead],
         noncommuting_integer_block_checks=4,scope='explicit 50-product integer scheme and that anchored completion only')
with Path('audit_F_at50_result.json').open('x') as q:json.dump(out,q,indent=2);q.write('\n')
print(json.dumps(out))
