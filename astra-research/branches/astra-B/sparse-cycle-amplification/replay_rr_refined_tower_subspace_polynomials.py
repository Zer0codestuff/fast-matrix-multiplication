#!/usr/bin/env python3
"""Binary invariant flag and exact descended additive polynomial equations."""
from pathlib import Path
from collections import Counter
import json
rt=Path(__file__).parent
def tm(a,b,pol):
 q=0;r=1<<(pol.bit_length()-1)
 while b:
  if b&1:q^=a
  a<<=1;b>>=1
  if a&r:a^=pol
 return q
poly=19;K=16
def mu(a,b):return tm(a,b,poly)
def trim(c):
 while len(c)>1 and not c[-1]:c.pop()
 return c
def mul(A,B):
 x=[0]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):x[i+j]^=mu(a,b)
 return trim(x)
def add(A,B):return trim([(A[i] if i<len(A) else 0)^(B[i] if i<len(B) else 0) for i in range(max(len(A),len(B)))])
def comp(A,B):
 x=[0]
 for a in reversed(A):x=add(mul(x,B),[a])
 return x
def val(A,x,pol=poly):
 y=0
 for a in reversed(A):y=tm(y,x,pol)^a
 return y
def psub(W):
 f=[1]
 for x in sorted(W):f=mul(f,[x,1])
 return f
W={0}
records=[]
checks=Counter()
expected=[0,1]+[0]*14+[1]
for k in range(5):
 P=psub(W)
 V={val(P,x) for x in range(K)}
 Q=psub(V)
 assert len(P)==(1<<k)+1 and len(Q)==(1<<(4-k))+1
 for F in (P,Q):
  assert F[1]==1 and all(c in (0,1) and (not c or (i>0 and i&(i-1)==0)) for i,c in enumerate(F))
 assert comp(Q,P)==expected
 assert {x for x in range(K) if val(P,x)==0}==W
 assert {x for x in range(K) if val(Q,x)==0}==V
 fibers=Counter(val(P,x) for x in range(K))
 assert set(fibers.values())=={1<<k}
 for pol in (11,37,131):
  for x in range(1<<(pol.bit_length()-1)):
   assert val(Q,val(P,x,pol),pol)==val(expected,x,pol)
   checks['primitive_degree_residue_checks']+=1
 if k<4:
  x=next(x for x in range(K) if mu(x,x)^x in W and x not in W)
  old=set(W);W|={x^a for a in W}
  assert old<W and all(mu(y,y) in W for y in W)
 records.append(dict(dimW=k,p_degree=len(P)-1,q_degree=len(Q)-1,root_fiber=1<<k,
                     p_support=[i for i,c in enumerate(P) if c],
                     q_support=[i for i,c in enumerate(Q) if c]))
out=dict(flag=records,exact_polynomial_compositions=5,**checks)
print(out)
(rt/'RR-SUNIT-REFINED-TOWER-UNIFORM-ADDITIVE-EQUATIONS-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
