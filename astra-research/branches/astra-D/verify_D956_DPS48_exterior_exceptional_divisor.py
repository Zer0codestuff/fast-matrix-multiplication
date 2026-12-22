#!/usr/bin/env python3
"""Explicit bounded diagonal puncture of the incidence tori and exact matrix-word coercivity."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import product
from flint import fmpq as Q,fmpq_poly,fmpq_mpoly_ctx,nmod_mat
from verify_D948_DPS48_explicit_palette_torus import model
from verify_D858_fixed_output_dps_arc import det
S=fmpq_mpoly_ctx.get(('r','t'),'lex');r,t=S.gens()
def obj(X,shape):
 A=np.empty(shape,object)
 for k,v in enumerate(X):A.flat[k]=v
 return A
def take(P,w): 
 D=P.to_dict()
 n=max((i for i,j in D if j==w),default=-1)
 return fmpq_poly([D.get((i,w),0)for i in range(n+1)])
def order(P):return min((j for i,j in P.to_dict()),default=10**9)
def lift(P):return sum(c*(1+t)**i*(1+r*t)**j for (i,j),c in P.to_dict().items())
def witness(A):
 p=1009;rows=[(i,j,(A[i]@A[j]).reshape(-1).tolist())for i,j in product(range(32),repeat=2)]
 def val(f,t):
  w=Q(f(t));return int(w.numerator)*pow(int(w.denominator),-1,p)%p
 def strip(f):
  u=fmpq_poly([0,1])
  while f and not f[0]:f=f//u
  return f
 z=fmpq_poly();minors=[]
 for x in (1,2,3,4,5,7,9,10,11,12,13,16,19,21):
  V=np.array([[val(f,x)for f in S]for i,j,S in rows],np.int64).T
  H,k=nmod_mat(16,len(rows),V.reshape(-1).tolist(),p).rref();assert k==16
  ix=[next(j for j in range(len(rows))if H[i,j])for i in range(16)]
  C=det([rows[i][2]for i in ix]);assert C and val(C,x)
  g=z.gcd(strip(C))
  if g!=z:
   z=g;minors.append(dict(sample=x,index_pairs=[list(rows[i][:2])for i in ix],nonzero_determinant=list(map(str,C.coeffs())),remaining_gcd=list(map(str,z.coeffs()))))
  if z.degree()==0:break
 assert z.degree()==0
 return minors
def main():
 P=model();res=[]
 for axis,(cyc,rev,sign,ea,da,W) in enumerate(P):
  l=np.array(sign,object);e=np.array([int(h==cyc[0])*sign[h]for h in range(4)],object)
  assert l@e==1
  B0=np.outer(e,l);I=np.eye(4,dtype=np.int64).astype(object)
  G=obj((int(i)*t+int(b)*(1-t)for i,b in zip(I.flat,B0.flat)),(4,4));H=obj((int(i)+int(b)*(t-1)for i,b in zip(I.flat,B0.flat)),(4,4))
  A=[];D=[]
  for u,v,d in W:
   U=obj(map(lift,v if rev else u),(4,))
   V=obj(map(lift,u if rev else v),(4,))
   N=np.outer(G@U,V@H);w=lift(d)*t;f=order(w);p=take(w,f)
   assert p and (p.degree()==0 or p.degree()==1 and not p[0])
   assert all(order(x)>=f for x in N.flat)
   m=obj((take(v,f)for v in N.flat),(4,4))
   if rev:m=m.T.copy()
   assert sum(np.diag(m))==p
   # Uniform use of r as denominator; scaling matrices by same nonzero r does not change any word span.
   A.append(obj((x*(fmpq_poly([0,1])//p)for x in m.flat),(4,4)))
   D.append(dict(num=[[str(c)for c in q.coeffs()]for q in m.flat],den=list(map(str,p.coeffs())),order=int(f)))
  C=witness(A)
  res.append(dict(vertex=axis,cycle=cyc,transpose_for_sparse=rev,gauge_right_idempotent=B0.tolist(),
          slot_limits=D,determinants=C))
  print('axis',axis,[(x['sample'],len(x['nonzero_determinant'])-1,x['remaining_gcd'])for x in C],flush=True)
 O=dict(axes=res,diagonal_boundary='x=1+t, y=1+r*t, r nonzero',base='D948')
 st=json.dumps(O,indent=2)+'\n';f=Path('verify-D956-DPS48-exterior-exceptional-divisor.json');f.write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
