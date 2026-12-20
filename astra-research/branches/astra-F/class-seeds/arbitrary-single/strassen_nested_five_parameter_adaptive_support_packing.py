#!/usr/bin/env python3
"""Cut generation: find a small slot cover, then build a fresh exact 2-local obstruction outside it."""
from pathlib import Path
from functools import lru_cache
import sys,json,time
P=Path(__file__).resolve().parent
S={'__file__':str(P/'strassen_nested_five_parameter_nonlinear_support_packing.py')}
exec(compile(Path(S['__file__']).read_text().split('def pivot_for(D)')[0],S['__file__'],'exec'),S)
rows,terms,support=S['rows'][:],S['terms'][:],S['support'][:]
v2,zz,fmpq=S['v2'],S['zz'],S['fmpq']
coli=S['cols'].index(None)
# A plain 2-adic integral constant is permitted without consuming any term.
rows.append(tuple(fmpq(j==coli) for j in range(len(S['cols']))));terms.append((-1,-1,-1));support.append(0)
groups={}
for i,a in enumerate(rows):
 u=next(x for x in a if x)
 e=v2(u);power=fmpq(2)**e;f=power/u;assert v2(f)==0
 groups.setdefault(tuple(x*f for x in a),[]).append((i,f))
print('unit-normalized unique contraction rows',len(groups),'including known integral constant',flush=True)
def add(a,b,t):
 X=a.copy()
 for u,v in b.items():
  z=X.get(u,zz)+t*v
  if z:X[u]=z
  elif u in X:del X[u]
 return X
def union(a):
 z=0
 for i in a:z|=support[i]
 return z
def pivot_for(D):
 R={}
 for a,L in groups.items():
  for i,f in L:
   if not support[i]&D:R[i]=(a,{i:f});break
 O=[]
 for j in range(len(S['cols'])):
  C=[(v2(a[j]),len(Q),union(Q).bit_count(),i) for i,(a,Q) in R.items() if a[j]]
  if not C:continue
  _,_,_,i=min(C);a,P0=R.pop(i)
  O.append((j,a,P0))
  for k,(b,R0) in list(R.items()):
   if not b[j]:continue
   e=b[j]/a[j];assert v2(e)>=0
   T=b[:j]+tuple(x-e*y for x,y in zip(b[j:],a[j:]))
   assert not T[j]
   R[k]=(T,add(R0,P0,-e))
 return O
def test(X,O):
 R={}
 for j,a,Q in O:
  if not X[j]:continue
  c=X[j]/a[j]
  if v2(c)<0:return None
  X=X[:j]+tuple(x-c*y for x,y in zip(X[j:],a[j:]))
  R=add(R,Q,c)
 return R if not any(X) else None
def prove(D):
 O=pivot_for(D);W=[test(X,O) for X in S['fixed']];H=[]
 for j in range(0,len(W),3):
  if W[j+2] is None:continue
  for k in (j,j+1):
   if W[k] is None:continue
   a,b=W[k],W[j+2];J=union(a)|union(b)
   H.append((J.bit_count(),len(a)+len(b),J,k,j+2,a,b))
 if not H:return None
 _,_,J,k,j,a,b=min(H,key=lambda f:f[:5])
 assert not J&D and all(v2(c)>=0 for c in list(a.values())+list(b.values()))
 zz0=S['zz'];num=S['num'];den2=S['den2']
 for u,A in ((k,a),(j,b)):
  assert sum((c*(num(*terms[i]) if support[i] else den2) for i,c in A.items()),zz0)==S['targets'][u]
 return {'assumed_bad':D,'support':J,'target_names':[S['names'][k],S['names'][j]],'proof_contractions':[[(*terms[i],str(c)) for i,c in sorted(A.items())] for A in (a,b)]}
def bits(x):
 while x:
  t=x&-x;yield t.bit_length()-1;x^=t
def getmin(S):
 E=[]
 for z in sorted(S,key=lambda x:(x.bit_count(),x)):
  if not any(z&a==a for a in E):E.append(z)
 def lower(R):
  L=0;z=0
  for h in R:
   if not h&z:L+=1;z|=h
  return L
 @lru_cache(None)
 def hit(R,k):
  if not R:return 0
  if k==0 or lower(R)>k:return -1
  x=R[0]
  opts=sorted(bits(x),key=lambda j:-sum(r>>j&1 for r in R))
  for j in opts:
   h=hit(tuple(z for z in R if not z>>j&1),k-1)
   if h>=0:return h|(1<<j)
  return -1
 for d in range(49):
  v=hit(tuple(E),d)
  if v>=0:return d,v,len(E),hit.cache_info().currsize
 assert False
P0=P/'strassen_nested_five_parameter_nonlinear_support_packing_m0.json'
P1=P/'strassen_nested_five_parameter_adaptive_support_packing_m0.json'
J=json.load(P1.open() if P1.exists() else P0.open())
W=J['certificates'];S0={p['support'] for p in W}
for z in range(int(sys.argv[1]) if len(sys.argv)>1 else 120):
 d,D,n,nn=getmin(S0);assert D.bit_count()==d
 if z%3==0:print(z,'certified',d,'hitting set',list(bits(D)),'supports',len(S0),'cache',nn,flush=True)
 ans=prove(D)
 if ans is None:
  print('no further certificate at',list(bits(D)),'lower',d,flush=True);break
 assert ans['support'] not in S0
 S0.add(ans['support']);W.append(ans)
 if z%4==0:P1.write_text(json.dumps({'proved_lower_fractionality':d,'certificates':W},indent=1)+'\n')
d,D,n,nn=getmin(S0)
P1.write_text(json.dumps({'proved_lower_fractionality':d,'certificates':W,'hitting_set_example':list(bits(D))},indent=1)+'\n')
print('final lower',d,'supports',len(S0),'hitting example',list(bits(D)),flush=True)
