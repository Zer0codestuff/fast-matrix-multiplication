#!/usr/bin/env python3
"""Private physical-lattice obstruction replay for verified exact 4x4 formulas."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog

def mul(A,B,n=4):return tuple(sum(A[n*i+k]*B[n*k+j] for k in range(n)) for i,j in product(range(n),repeat=2))
def pure(t,m):return mul(mul(t[m],t[(m+1)%3]),t[(m+2)%3])
def trace(A):return sum(A[5*i] for i in range(4))
def pairtrace(A,B):return sum(A[4*i+j]*B[4*j+i] for i,j in product(range(4),repeat=2))
def val(f,p=2):
 f=Q(f)
 if not f:return 99999
 a,b=abs(f.numerator),f.denominator;v=0
 while a%p==0:a//=p;v+=1
 while b%p==0:b//=p;v-=1
 return v

def mask(A):
 assert all(val(x)>=0 for x in A)
 return sum((x.numerator&1)<<j for j,t in enumerate(A) for x in [Q(t)])

def mul2(a,b):
 c=0
 for j in range(4):
  x=a>>(4*j)&15
  c|=__import__('functools').reduce(int.__xor__,((b>>(4*k)&15) for k in range(4) if x>>k&1),0)<<(4*j)
 return c

def clos(X):
 D={};B=[]
 def add(x):
  y=x
  while x:
   i=x.bit_length()-1
   if i not in D:D[i]=x;B.append(y);return True
   x^=D[i]
  return False
 add(0x8421)
 for x in X:add(x)
 start=len(D)
 for x in B:
  for y in B:
   add(mul2(x,y));add(mul2(y,x))
  if len(D)==16:break
 return start,len(D)

T=list(catalog());assert len(T)==19
J=json.load(open(P/'strassen_nested_seed49_5081.json'))
T.extend((f'nested49-{j["id"]}',j['factors_Z']) for j in J[:5])
ANS=[]
for name,rows in T:
 assert len(rows) in (48,49)
 C=[ [pure(t,m) for t in rows] for m in range(3)]
 spans=[clos([mask(A) for A in s if all(val(x)>=0 for x in A)]) for s in C]
 bad_terms=[i for i,t in enumerate(rows) if sum(min(val(v) for v in x) for x in t)<0]
 same={}
 for m,S in enumerate(C):
  b=min((val(trace(A)),i,str(trace(A))) for i,A in enumerate(S));
  if b[0]<0:same[str(m)]={'v2':b[0],'word':[b[1]],'trace':b[2]};continue
  q=min((val(pairtrace(A,B)),i,j,str(pairtrace(A,B))) for (i,A),(j,B) in combinations_with_replacement(enumerate(S),2))
  if q[0]<0:same[str(m)]={'v2':q[0],'word':[q[1],q[2]],'trace':q[3]}
 print(name,'2-integral cyclic span/algebra ranks',spans,'nonintegral terms',len(bad_terms),'trace witnesses',same,flush=True)
 ANS.append((name,len(rows),spans,bad_terms,same))
(P/'strassen_nested_cyclic_cyclic_lattice_audit_m0.json').write_text(json.dumps(ANS,separators=(',',':'))+'\n')
