#!/usr/bin/env python3
"""Look for exact physical-gauge pole witnesses as D881's old y→∞."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import product,combinations,permutations
from flint import fmpq_poly
from verify_D873_DPS48_full_tangent import raw
from verify_D934_DPS48_six_palette_residual_support import make_poly,R

def main():
 P='verify-D881-DPS48-fixed-U-rational-surface.json'
 Y,order=make_poly(P);z=json.loads(Path(P).read_bytes());assert order==[1,2,0]
 T,ds,_=raw();U=T[:,0].reshape(48,4,4).astype(object)
 X=Y[:,0];Z=Y[:,1]
 D=R.from_dict({tuple(k):q for k,q in z['denominator']})
 def ylevel(A):
  M=A.to_dict()
  return max((j for i,j in M),default=-1)
 def lvl(A,n):
  O=A.to_dict()
  m=max((i for i,j in O if j==n),default=-1)
  return fmpq_poly([O.get((i,n),0)for i in range(m+1)])
 d=ylevel(D);assert d==4
 root=fmpq_poly()
 p=[]
 def tr(i,j,k):return sum(np.diag(U[i]@X[j]@Z[k]))
 for i,j in combinations(range(48),2):
  for a in range(3):
   h=[i]*3;k=[j]*3;h[a]=j;k[a]=i
   f=tr(*h)*tr(*k)
   w=ylevel(f)
   if w<=4*d:continue
   g=lvl(f,w);v=root.gcd(g)
   if v!=root:
    root=v
    p.append(dict(pair=[i,j],axis=a,buoyancy=int(w-4*d),num_coefficients=list(map(str,g.coeffs())),triple_traces=[h,k]))
  if root.degree()==0:break
 print('pole gcd',root,p,flush=True)
 M=[]
 for i in range(48):
  a,b=[max(ylevel(i)for i in F[i].flat)for F in (X,Z)]
  M.append(a+b-8)
 O=dict(source=P,positive_y_order_invariant_list=p,leading_gcd=list(map(str,root.coeffs())),
    leading_denominator=list(map(str,lvl(D,d).coeffs())),raw_atom_pole_orders=list(map(int,M)))
 f=Path('verify-D954-DPS48-diagonal-limit-pole-contractions.json')
 st=json.dumps(O,indent=2)+'\n';f.write_text(st);print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
