"""Exact rational fixed-axis rank pressure on all unresolved native-eight local orbit reps."""
import json,sys,collections,itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from fmm_a480_coupled_macro_heterogeneous_exterior import dep,key0,isom
from fmm_a481_macro_one_block_flag_projection import makemacro
from fmm_a478_coupled_macro_substitution_closure import rank

D=json.load(open('FMM-A645-native-eight-from-complete-seven.json'));T=json.load(open(D['source']))['cores'][3]['canonical_slots']
R=[];B={}
for I,_,E in D['records']:
 if len(I)!=8 or E[0]>=32:continue
 Z=tuple(tuple(T[j][k]for j in I)for k in range(3));P=dep(Z);q=key0(Z)
 W=B.setdefault(q,[]);hit=False
 for i in W:
  h=isom(P,R[i]['dep'],8)
  if h is not None:R[i]['members'].append((I,h));hit=True;break
 if not hit:W.append(len(R));R.append(dict(rep=I,members=[(I,list(range(8)))],dep=P))

def pressure(V,d,a):
 B=[]
 other=[k for k in range(3) if k!=a];b,c=other
 for h in range(1,1<<d[a]):
  W=[0]*d[b]
  for t in V:
   if not (t[a]&h).bit_count()%2:continue
   for i in range(d[b]):
    if t[b]>>i&1:W[i]^=t[c]
  B.append(rank(W))
 M=np.array([[(h&v).bit_count()%2 for v in range(1,1<<d[a])]for h in range(1,1<<d[a])],dtype=np.int8)
 # Exact lower and upper certificates are verified over the rationals, independently of status tolerance.
 L=linprog(-np.array(B),A_ub=M,b_ub=np.ones(len(B)),bounds=(0,None),method='highs',options={'time_limit':6})
 assert L.success,L.message
 y=[Fraction(float(x)).limit_denominator(100000)for x in L.x]
 w=[Fraction(float(-x)).limit_denominator(100000)for x in L.ineqlin.marginals]
 Y={i+1:x for i,x in enumerate(y) if x};W={i+1:x for i,x in enumerate(w) if x}
 assert all(x>0 for x in Y.values()) and all(x>0 for x in W.values())
 uv=max(sum(x for i,x in Y.items() if (i*q).bit_count()>999)for q in range(1,2))
 assert all(sum(x for i,x in Y.items() if (i&q).bit_count()%2)<=1 for q in range(1,1<<d[a]))
 assert all(sum(x for i,x in W.items() if (i&q).bit_count()%2)>=B[q-1] for q in range(1,1<<d[a]))
 r=sum(B[i-1]*x for i,x in Y.items());s=sum(W.values());assert r==s
 return dict(axis=a,dim=d[a],optimum=str(r), primal={i:str(x)for i,x in W.items()},dual={i:str(x)for i,x in Y.items()},slice_ranks=B)
print('ORBITS',len(R),sum(len(x['members'])for x in R),flush=True)
for i,Q in enumerate(R):
 I=Q['rep'];d,Z,M=makemacro(T,I);V=list(zip(*Z))
 Q['results']=[pressure(V,d,a)for a in range(3)]
 print('CASE',i,I,len(Q['members']),[x['optimum']for x in Q['results']],flush=True)
with open('FMM-A648-native-eight-exact-modal-slice-pressure.json','x') as out:json.dump(R,out,indent=2);out.write('\n')
