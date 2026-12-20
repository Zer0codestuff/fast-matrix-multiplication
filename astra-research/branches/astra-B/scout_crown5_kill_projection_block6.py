"""Small exterior blocks behind the q7 projection which kills one factor."""
from itertools import combinations
from flint import nmod_mat
from random import Random
import numpy as np
from pathlib import Path
import json
p=65521
pairs=list(combinations(range(6),2));triples=list(combinations(range(6),3))
def rank(A):return nmod_mat(np.asarray(A,dtype=np.int64).tolist(),p).rank()
def build(V,seed):
 # Model five label coefficient pairs modulo a common baseline; order
 # chooses the three basis labels, then free label, last baseline.
 R=Random(seed);T=np.asarray([[R.randrange(-7,8)for j in range(2)]for i in range(6)],dtype=np.int64)
 Z=np.asarray(V[:-1],dtype=np.int64)-V[-1];w=Z[3]
 k=next((i for i in range(2)if w[i]),None)
 if k is None:return
 h=1-k;w0=pow(int(w[k]),-1,p)
 T[:,k]=(-Z[:3].ravel()-w[h]*T[:,h])*w0%p
 W=[np.eye(6,dtype=np.int64)[:,2*i:2*i+2]for i in range(3)]+[T]
 W.append(-sum(W))
 A=[];B=[]
 for X,Y in [tuple(R.T)for R in W]:
  A.extend([[int((X[i]*Y[j]-X[j]*Y[i])*int(k==v)+(X[k]*Y[i]-X[i]*Y[k])*int(j==v)+(X[j]*Y[k]-X[k]*Y[j])*int(i==v))%p for i,j,k in triples]for v in range(6)])
  B.extend([[int(X[i])*int(j==v)-int(X[j])*int(i==v)for i,j in pairs]+[int(Y[i])*int(j==v)-int(Y[j])*int(i==v)for i,j in pairs]for v in range(6)])
 return rank(A),rank(B)
def go():
 V=[('local',[(1,0),(0,0),(0,0),(0,0),(0,0)]),('two-A',[(1,0),(1,0),(0,0),(0,0),(0,0)]),('two-same',[(1,1),(1,1),(0,0),(0,0),(0,0)]),('two-opp',[(1,-1),(-1,1),(0,0),(0,0),(0,0)]),('two-mix',[(1,0),(0,1),(0,0),(0,0),(0,0)]),('three-collinear',[(1,0),(2,0),(3,0),(0,0),(0,0)]),('three-few',[(1,1),(1,1),(2,2),(0,0),(0,0)]),('three-var',[(1,1),(0,2),(2,0),(0,0),(0,0)]),('presumably general',[(2,3),(4,7),(9,2),(3,4),(1,1)])]
 O=[]
 from itertools import permutations
 for key,R in V:
  seen=set();D=[]
  for Z in permutations(R):
   if Z in seen:continue
   seen.add(Z)
   Q=[build(Z,k)for k in (42,43)]
   if Q[0] is None:continue
   D.append([Z,Q])
  r=sorted(set(tuple(v)for _,X in D for v in X))
  print(key,r,flush=True)
  O.append([key,D])
 Path('B-E35-CROWN5-KILL-TERM-PROJECTION-BLOCK6-SCOUT.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':go()
