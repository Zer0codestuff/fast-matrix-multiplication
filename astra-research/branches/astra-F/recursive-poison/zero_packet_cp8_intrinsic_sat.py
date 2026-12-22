#!/usr/bin/env python3
"""Scoped lower bound for the intrinsic CP-eight 7×4×7 witness."""
import sys,json,time
from pathlib import Path
from zero_packet_cp7_full_bank import bits
from zero_packet_cp8_intrinsic_legal import legal
Q=Path(__file__).parent
sys.path.insert(0,str(Q.parent/'sat-local/vendor'))
from pysat.solvers import Cadical195
from pysat.card import CardEnc,EncType
assert len(sys.argv)==3
line,cap=map(int,sys.argv[1:])
seed=next(z for z in json.loads((Q/'zero_packet_cp8_restricted_min_result.json').read_text()) if z['full_chart']==line)
A=list(legal(seed['V']));n=len(A); r=seed['shape'][0]*seed['shape'][1]*seed['shape'][2];g=r+1
groups=[[] for j in range(g)]
for i,(v,h,_) in enumerate(A,1):
 for j in bits(v|(h<<r)):groups[j].append(i)
N=n;cnf=[]
# Gaussian reduce parity rows without the final carry bit, preserving affine signs.
pivs={}
for j,L in enumerate(groups):
 x=sum(1<<(i-1) for i in L); h=int(j==r)
 while x:
  k=(x&-x).bit_length()-1
  if k not in pivs: pivs[k]=(x,h);break
  y,q=pivs[k];x^=y;h^=q
 else: assert not h
for j in sorted(pivs,reverse=True):
 x,h=pivs[j]
 for k in pivs:
  if k<j:
   y,q=pivs[k]
   if y>>j&1:pivs[k]=(y^x,q^h)
for X,h in pivs.values():
 L=[i+1 for i in bits(X)];acc=L[0]
 for v in L[1:]:
  N+=1
  cnf.extend([[acc,v,-N],[-acc,-v,-N],[acc,-v,N],[-acc,v,N]])
  acc=N
 cnf.append([acc if h else -acc])
C=CardEnc.atmost(lits=list(range(1,n+1)),bound=cap,top_id=N,encoding=EncType.seqcounter)
cnf.extend(C.clauses);N=max(C.nv,N)
out=Q/f'zero_packet_sub28_induced_chart{line}_cap{cap}'
with out.with_suffix('.cnf').open('w') as f:
 print('p cnf',N,len(cnf),file=f)
 for L in cnf: print(*L,0,file=f)
print(f'start {line=} {cap=} atoms={n} parity_rank={len(pivs)} vars={N} clauses={len(cnf)}',flush=True)
t=time.monotonic()
with Cadical195(bootstrap_with=cnf,with_proof=True) as S:
 res=S.solve()
 print('sat',res,'elapsed',time.monotonic()-t,flush=True)
 if not res:
  out.with_suffix('.drat').write_text('\n'.join(S.get_proof())+'\n')
 else:
  T=[i for i in S.get_model() if 0<i<=n]
  x=h=0
  for i in T: v,w,_=A[i-1];x^=v;h^=w
  assert x==0 and h==1 and len(T)<=cap
  print('verified model length',len(T))
