#!/usr/bin/env python3
"""Track the known exact five-parameter splice into the triple exterior exceptional point."""
from pathlib import Path
import numpy as np,json
from itertools import product
from flint import fmpq as Q,fmpq_poly
from collections import Counter

def arr(X,shape):
 A=np.empty(shape,object)
 for k,v in enumerate(X):A.flat[k]=v
 return A
def poly(M):return fmpq_poly(M)
def val(F):return next((i for i in range(len(F))if F[i]),10**6)
def valm(A):return min(val(f)for f in A.flat)
def power(m):return poly([0]*m+[1])
def slow(f,i):return f[i] if i>=0 else Q(0)

def main():
 P=Path('verify-D887-DPS48-five-parameter-splice.json');J=json.loads(P.read_bytes())
 r=J['channels_per_slot'];cuts=np.r_[0,np.cumsum(r)]
 def build(x0,x2,e0,e2,e1=0):
  L=[];R=[];D=[]
  for a,X in enumerate(J['local_vertex_tapes']):
   Y=1 if a==1 else (e0 if a==0 else e2);x=x0 if a==0 else x2
   DD=J['denominators'][a]
   if a==1:
    T=poly([-2])+power(e1)if e1 else poly([-2])
    def spell(k):return T**k[0]
   else:
    # Each input is homogeneous-clipped from the same raw degree in old y.
    m=max(k[1]for rr in (X['L_channels'],X['R_channels'],DD)for k,v in rr)
    def spell(k):return Q(x)**k[0]*power(Y*(m-k[1]))
   D.append(sum(spell(k)*v for k,v in DD)*X['scale'])
   for dest,key in [(L,'L_channels'),(R,'R_channels')]:
    M=[poly([])for _ in range(256)]
    assert cuts[-1]==64
    for k,W in X[key]:
     h=spell(k)
     for i,v in W:M[i]+=h*v
    dest.append(arr(M,(64,4)))
  Z=[];E=[]
  for a in range(3):
   b=(a+1)%3
   Z.append([L[a][cuts[i]:cuts[i+1]].T@R[b][cuts[i]:cuts[i+1]]for i in range(48)])
   E.append(D[a]*D[b])
  vals=[]
  for i in range(48):
   v=[valm(Z[a][i])-val(E[a])for a in range(3)]
   vals.append(v)
  return Z,E,vals,D
 trials=[]
 for x0,x2,e0,e2 in [(0,-2,1,1),(0,-2,1,2),(0,-2,2,1),(-2,0,1,1),(1,-3,1,1),(0,0,1,1),(-2,-2,1,1)]:
  Z,E,V,D=build(x0,x2,e0,e2)
  H=Counter(map(sum,V[32:]));assert not any(map(sum,V[:32]))
  print(x0,x2,e0,e2,'core Laurent poles',H,'integer denominator leaders',[str(f[val(f)])for f in E],flush=True)
  trials.append(dict(x_old_0=x0,x_old_2=x2,scales=[e0,e2],middle_old_t=-2,
      tensor_factor_valuations_by_slot=V,border_trace_tape='D887'))
 out=dict(trials=trials,scope='Raw splice gauges only; exterior is finite; char0 border-rank<=16 of residual.')
 f=Path('scout-D990-DPS48-triple-exceptional-border-residual.json');f.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
