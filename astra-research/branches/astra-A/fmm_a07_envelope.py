"""Deterministic finite-field nonzero-minor certificates for three original group envelopes."""
import argparse,hashlib,json
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
from fmm_a01_extract import data

def raw(D,role,p):
  j,k=(role+1)%3,(role+2)%3
  groups=defaultdict(list)
  for n,t in enumerate(D):
    f=next(v for v in t[role] if v); groups[tuple(v/f for v in t[role])].append(n)
  cols=[(n,n) for n in range(len(D))]
  cols += [(x,y) for g in groups.values() for x in g for y in g if x!=y]
  m=len(D[0][j]);n=len(D[0][k])
  A=np.empty((m*n,len(cols)),dtype=np.int64)
  def rg(v):return [z.numerator*pow(z.denominator,-1,p)%p for z in v]
  B=np.asarray([rg(x[j]) for x in D],dtype=np.int64)
  C=np.asarray([rg(x[k]) for x in D],dtype=np.int64)
  for c,(x,y) in enumerate(cols):A[:,c]=np.multiply.outer(B[x],C[y]).ravel()%p
  return A,cols

def minor(A,p):
  M=A.copy();R,C=M.shape;rows=np.arange(R);det=1;r=0
  for x in range(C):
     piv=np.flatnonzero(M[r:,x])
     if not len(piv):break
     y=r+int(piv[0]);M[[r,y]]=M[[y,r]];rows[[r,y]]=rows[[y,r]]
     z=int(M[r,x]);det=det*z%p
     v=(M[r+1:,x]*pow(z,-1,p))%p
     ids=np.flatnonzero(v)
     M[r+1+ids,x:]=(M[r+1+ids,x:]-v[ids,None]*M[r,None,x:])%p
     r+=1
  return rows[:r].tolist(),det

def square_det(A,p):
  assert len(A)==len(A[0])
  M=[list(map(int,r)) for r in A];D=1
  for i,t in enumerate(M):
    j=next((k for k in range(i,len(M)) if M[k][i]),None)
    if j is None:return 0
    if i!=j:M[i],M[j]=M[j],M[i];t=M[i];D=-D
    v=t[i];D=D*v%p;b=pow(v,-1,p)
    for k in range(i+1,len(M)):
       u=M[k][i]*b%p
       if u:M[k][i:]=[(x-u*y)%p for x,y in zip(M[k][i:],t[i:])]
  return D%p

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--verify',type=Path)
  a=p.parse_args();shape,T=data(a.input)
  rr=[]; P=(65521,65537)
  if a.verify:
    old=json.loads(a.verify.read_bytes())
    for z in old['projections']:
      m,p=z['mode'],z['prime'];A,h=raw(T,m,p);assert len(h)==z['columns']
      d=square_det(A[z['rows'],:],p);assert d==z['det']!=0
      rr.append((m,p,d))
    print('Independent square-minor determinants:',rr);return
  for k in range(3):
    for p in P:
       A,c=raw(T,k,p);r,d=minor(A,p)
       assert len(r)==len(c) and d!=0
       rr.append(dict(mode=k,prime=p,projection_size=A.shape[0],columns=len(c),rows=r,det=d))
       print(k,p,len(c),d,flush=True)
  D=dict(format=shape,rank=len(T),projections=rr,input_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest(),
     field_note='Any determinant nonzero modulo a prime coprime to all coefficients is nonzero over Q.')
  with a.output.open('x') as q:json.dump(D,q,indent=2);q.write('\n')
if __name__=='__main__':main()
