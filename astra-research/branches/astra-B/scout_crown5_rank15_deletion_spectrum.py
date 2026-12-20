"""Finite-field scout for weight-root obstructions to l5 rank15 terms."""
from itertools import combinations
from pathlib import Path
from flint import nmod_mat
from random import Random
import numpy as np
import json
from scout_E35_crown_multi_duplicate_koszul import build
from certify_crown6_two_exception_deletion_macaulay import rcols
p=65521;n=10;Q=list(combinations(range(5),3));P=list(combinations(range(5),2))
def orient(t):return (-1)**sum(x>y for i,x in enumerate(t)for y in t[i+1:])
C=[]
for e in P:
 f=tuple(x for x in range(5)if x not in e)
 C.extend((Q.index(f)*n+i,orient(e+f))for i in range(n))
def go():
 O=[]
 rr=Random(81)
 test=[('mean',[]),('local-A',[(0,1,0)]),('local-mix',[(0,1,2)]),('two-A',[(0,1,0),(2,1,0)]),('two-same',[(0,1,1),(2,1,1)]),('two-mix',[(0,1,2),(2,2,1)]),('three',[(j,1+j,2+j*j)for j in range(3)]),('many',[(j,rr.randrange(10),rr.randrange(10))for j in range(5)])]
 for seed in range(129085,129091):
  G,_,X0=build(5,seed,[]);F=np.asarray([[a*x for x in G[j]]for j,a in C],dtype=np.int64)%p
  if len(I:=rcols(F,p))!=85:continue
  M=nmod_mat(F[np.ix_(I,I)].tolist(),p).inv();T=[]
  for key,A in test:
   z=np.ones(n,dtype=np.int64)
   for i,x,y in A:z[i]+=x;z[i+5]+=y
   z[5:]+=(z[:5].sum()-z[5:].sum())*pow(5,-1,p)
   z%=p;X=np.asarray(X0,dtype=np.int64)@z%p
   Y=np.zeros((100,10),dtype=np.int64)
   for k,e in enumerate(P):
    for i,w in enumerate(X):
     if i not in e:
      j=Q.index(tuple(sorted((i,*e))))
      Y[10*j:10*j+10,k]=orient((i,*e))*w*z%p
   Q0=np.asarray([Y[j]*a%p for j,a in C],dtype=np.int64)
   V0=np.zeros((10,100),dtype=np.int64)
   for i in range(10):V0[i,10*i:10*i+10]=z
   f=(nmod_mat(V0[:,I].tolist(),p)*M*nmod_mat(Q0[I].tolist(),p)).charpoly()
   F0,r=f.factor(),f.roots()
   D=dict(case=key,degree_list=[(g.degree(),k)for g,k in F0[1]],coeff=[int(v)for v in f],roots=[(int(u),k)for u,k in r if u])
   print(seed,key,D['degree_list'],D['roots'],flush=True);T.append(D)
  O.append(dict(seed=seed,results=T))
 Path('B-E35-CROWN5-RANK15-DELETE-TERM-SPECTRUM-SCOUT.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':go()
