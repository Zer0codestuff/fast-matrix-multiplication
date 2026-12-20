"""Lagrangian restriction of the q7 Schur pair form; scalar-free rank15 screen."""
from itertools import combinations
from pathlib import Path
from flint import nmod_mat
from random import Random
import numpy as np
import json
from scout_E35_crown_other_koszul_projections import build
from certify_crown6_two_exception_deletion_macaulay import rcols
p=65521;n=10;Q=list(combinations(range(7),4));P=list(combinations(range(7),3))
def orient(t):return (-1)**sum(x>y for i,x in enumerate(t)for y in t[i+1:])
C=[]
for e in P:
 f=tuple(x for x in range(7)if x not in e)
 C.extend((Q.index(f)*n+i,orient(e+f))for i in range(n))
def go():
 O=[]
 rr=Random(81)
 test=[('mean',[]),('local-A',[(0,1,0)]),('local-mix',[(0,1,2)]),('two-A',[(0,1,0),(2,1,0)]),('two-same',[(0,1,1),(2,1,1)]),('two-mix',[(0,1,2),(2,2,1)]),('three',[(j,1+j,2+j*j)for j in range(3)]),('many',[(j,rr.randrange(10),rr.randrange(10))for j in range(5)])]
 import sympy as s
 raw=json.loads(Path('B-E35-CROWN-UNWEIGHTED-REAL-EXACT.json').read_bytes())['cases'][0]
 from fractions import Fraction as F
 f=lambda x:F(x).numerator*pow(F(x).denominator,-1,p)%p
 rt=next(iter(s.sqrt_mod(f(raw['sqrt_parameter']),p,all_roots=True)),None)
 if rt is None:raise ValueError('p not split')
 Z0=[(f(a)+rt*f(b))%p for a,b in raw['terms'][0][1]]
 ZL=[(f(a)+rt*f(b))%p for a,b in raw['terms'][1][1]]
 test=[('exact-rational-anchor',Z0),('exact-quadratic-anchor',ZL)]
 for seed in range(129085,129092):
  G,_,X0=build(5,seed,[],7);F=np.asarray([[a*x for x in G[j]]for j,a in C],dtype=np.int64)%p
  if len(I:=rcols(F,p))!=294:continue
  M=nmod_mat(F[np.ix_(I,I)].tolist(),p).inv();T=[]
  for key,A in test:
   z=np.asarray(A,dtype=np.int64)
   z%=p;X=np.asarray(X0,dtype=np.int64)@z%p
   if not X[-1]:continue
   R=[]
   for k in range(6):
    V=[]
    for a,b in combinations([j for j in range(6)if j!=k],2):
     Y=np.zeros(350,dtype=np.int64)
     e=(k,a,b)
     for i,w in enumerate(X):
      if i not in e:
       j=Q.index(tuple(sorted((i,*e))))
       Y[10*j:10*j+10]=orient((i,*e))*w*z%p
     V.append([s*Y[j]%p for h in I for j,s in [C[h]]])
    A0=nmod_mat(np.array(V,dtype=np.int64).tolist(),p);B0=A0*M*A0.transpose();R.append(B0.rank())
   print(seed,key,R,flush=True)
   T.append([key,R])
  O.append([seed,T])
 Path('B-E35-CROWN5-RANK15-LAGRANGIAN-PFAFFIAN-CALIBRATION.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':go()
